import Mettapedia.Combinatorics.WitnessRigidity.QuantileCells

/-!
# A cover alternative for realizing marginals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {μ : ∀ i, A i → M} {m : M} {s : Finset (∀ i, A i)}

theorem Realizes.price [Fintype I] {t : Finset Ω} {w : Ω → M} {f : Ω → ∀ i, A i}
    (h : Realizes t w f μ m) (hs : ∀ z ∈ t, 0 < w z → f z ∈ s)
    {c : Finset (Sigma A)} (hc : Hits s cells c) :
    m ≤ ∑ v ∈ c, quota μ v := by
  let r := t.filter (fun z => 0 < w z)
  have he : ∑ z ∈ r, w z = m :=
    (sum_filter_of_ne fun z hz hn => (h.nn z hz).lt_of_ne hn.symm).trans h.total
  have hp : Packing r (fun z => cells (f z)) (quota μ) r w := by
    refine ⟨Subset.rfl,fun _ hz => (mem_filter.mp hz).2.le,?_⟩
    rintro ⟨i,a⟩
    change _ ≤ μ i a
    rw [← h.marg]
    unfold usage mass
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [r,mem_filter,mem_cells] at hz ⊢
      exact ⟨hz.1.1,hz.2⟩
    · intro z hz _
      simp only [mem_filter] at hz
      exact h.nn z hz.1
  exact he.symm.trans_le (hp.bound fun z hz => hc _ (hs z (mem_filter.mp hz).1
    (mem_filter.mp hz).2))

variable [∀ i, LinearOrder (A i)]

omit [IsOrderedAddMonoid M] in
theorem trim_mass {t : Finset Ω} {w : Ω → M} (hn : ∀ z ∈ t, 0 ≤ w z)
    (f : Ω → B) (a : B) :
    mass (t.filter (fun z => 0 < w z)) w f a = mass t w f a := by
  unfold mass
  apply sum_subset (filter_subset_filter _ (filter_subset _ _))
  intro z hz h
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact ((hn z hz).eq_of_not_lt (fun hp =>
    h (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hp⟩,he⟩))).symm

omit [IsOrderedAddMonoid M] in
theorem positive_part {t : Finset (∀ i, A i)} {w : (∀ i, A i) → M}
    (h : Realizes t w id μ m) (hc : ∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x) :
    Sorted (t.filter (fun x => 0 < w x)) w μ m := by
  refine ⟨⟨fun _ hx => (mem_filter.mp hx).2.le,?_,?_⟩,fun _ hx => (mem_filter.mp hx).2,
    fun x hx y hy => hc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1⟩
  · exact (sum_filter_of_ne fun z hz hn => (h.nn z hz).lt_of_ne hn.symm).trans h.total
  · intro i a
    exact (trim_mass h.nn _ a).trans (h.marg i a)

variable [Fintype I] [∀ i, Fintype (A i)]

/-- All cover inequalities suffice on any sublattice. -/
theorem realizable_iff (hs : Closed s) (hμ : Rows μ m) (hm : 0 ≤ m) :
    (∃ t w, t ⊆ s ∧ Sorted t w μ m) ↔
      ∀ c, Hits s cells c → m ≤ ∑ v ∈ c, quota μ v := by
  constructor
  · rintro ⟨t,w,ht,h⟩ c hc
    exact h.toRealizes.price (fun _ hz _ => ht hz) hc
  intro hall
  cases isEmpty_or_nonempty I with
  | inl h =>
    rcases s.eq_empty_or_nonempty with h|⟨z,hz⟩
    · subst s
      have hh := hall ∅ (by simp [Hits])
      refine ⟨∅,fun _ => 0,Subset.rfl,⟨?_,by simp,by simp⟩⟩
      exact ⟨by simp,le_antisymm (by simpa using hm) hh,fun i => isEmptyElim i⟩
    · have h : Realizes {z} (fun _ => m) id μ m :=
        ⟨fun _ _ => hm,by rw [sum_singleton],fun i => isEmptyElim i⟩
      exact ⟨_,_,(filter_subset _ _).trans (singleton_subset_iff.mpr hz),
        positive_part h (by simp)⟩
  | inr h =>
    obtain ⟨i⟩ := h
    have hex : ∀ z ∈ s, (cells z).Nonempty :=
      fun z _ => ⟨⟨i,z i⟩,(mem_cells z i _).mpr rfl⟩
    obtain ⟨t,w,c,hp,hst,hc,he⟩ := optimal hs compatible hex (quota μ)
      (fun v => hμ.nn v.1 v.2)
    have hne : Nonempty I := ⟨i⟩
    exact ⟨_,_,(filter_subset _ _).trans hp.inside,
      positive_part (tight_rows hμ hp ((hall c hc.hits).trans_eq he.symm)) hst.chain⟩

theorem exists_sorted (hμ : Rows μ m) (hm : 0 ≤ m) :
    ∃ t w, Sorted t w μ m := by
  have hs : Closed (univ : Finset (∀ i, A i)) :=
    ⟨fun _ _ _ _ => mem_univ _,fun _ _ _ _ => mem_univ _⟩
  obtain ⟨t,w,_,h⟩ := (realizable_iff hs hμ hm).mpr fun _ => cover_bound hμ
  exact ⟨t,w,h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
