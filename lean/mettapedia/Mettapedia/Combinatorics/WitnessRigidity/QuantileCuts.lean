import Mettapedia.Combinatorics.WitnessRigidity.QuantileWindow

/-!
# Every lower orthant cuts an ordered support on just one row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable [∀ i, LinearOrder (A i)]
variable {μ : ∀ i, A i → M} {m : M}
variable {t : Finset (∀ i, A i)} {w : (∀ i, A i) → M}

/-- A finite nonempty subset of a chain has a least element. -/
theorem first {B : Type*} [PartialOrder B] {s : Finset B}
    (chain : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) (h : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty h).elim
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨a,by simp,by simp⟩
    obtain ⟨b,hb,hb'⟩ := ih
      (fun x hx y hy => chain x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) h
    rcases chain a (mem_insert_self _ _) b (mem_insert_of_mem hb) with g|g
    · refine ⟨a,mem_insert_self _ _,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hs
      · exact le_rfl
      · exact g.trans (hb' y hs)
    · refine ⟨b,mem_insert_of_mem hb,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hs
      · exact g
      · exact hb' y hs

omit [IsOrderedAddMonoid M] in
theorem Sorted.cut [Nonempty I] (h : Sorted t w μ m) (x : ∀ i, A i) :
    ∃ i, ∀ z ∈ t, z ≤ x ↔ z i ≤ x i := by
  let r := t.filter (fun z => ¬ z ≤ x)
  rcases r.eq_empty_or_nonempty with he|he
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i,fun z hz => ⟨fun h => h i,fun _ => by
      by_contra hn
      have hr : z ∈ r := mem_filter.mpr ⟨hz,hn⟩
      rw [he] at hr
      exact notMem_empty _ hr⟩⟩
  obtain ⟨y,hy,hmin⟩ := first (s := r)
    (fun u hu v hv => h.chain u (mem_filter.mp hu).1 v (mem_filter.mp hv).1) he
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, y i ≤ x i from (mem_filter.mp hy).2)
  refine ⟨i,fun z hz => ⟨fun h => h i,fun hzi => ?_⟩⟩
  by_contra hn
  exact hi ((hmin z (mem_filter.mpr ⟨hz,hn⟩) i).trans hzi)

theorem Realizes.upper {s : Finset Ω} {q : Ω → M} {f : Ω → ∀ i, A i}
    (h : Realizes s q f μ m) (x : ∀ i, A i) (i : I) [Fintype (A i)] :
    ∑ z ∈ s with f z ≤ x, q z ≤ ∑ a with a ≤ x i, μ i a := by
  rw [h.event i]
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2 i⟩
  · exact fun z hz _ => h.nn z (mem_filter.mp hz).1

omit [IsOrderedAddMonoid M] in
theorem Sorted.attains [Nonempty I] [∀ i, Fintype (A i)]
    (h : Sorted t w μ m) (x : ∀ i, A i) :
    ∃ i, cdf t w x = ∑ a with a ≤ x i, μ i a := by
  obtain ⟨i,hi⟩ := h.cut x
  refine ⟨i,?_⟩
  rw [h.toRealizes.event i,cdf]
  congr 1
  exact filter_congr hi

theorem Sorted.maximal [∀ i, Fintype (A i)] {s : Finset Ω} {q : Ω → M} {f : Ω → ∀ i, A i}
    (h : Sorted t w μ m) (g : Realizes s q f μ m) (x : ∀ i, A i) :
    ∑ z ∈ s with f z ≤ x, q z ≤ cdf t w x := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    have hh : ∀ y : (∀ i, A i), y ≤ x := fun _ i => isEmptyElim i
    rw [cdf,filter_true_of_mem (fun z _ => hh (f z)),filter_true_of_mem (fun z _ => hh z),
      g.total,h.total]
  | inr he =>
    obtain ⟨i,hi⟩ := h.attains x
    exact (g.upper x i).trans_eq hi.symm

theorem Sorted.unique [∀ i, Fintype (A i)] {t' : Finset (∀ i, A i)} {w' : (∀ i, A i) → M}
    (h : Sorted t w μ m) (h' : Sorted t' w' μ m) :
    atom t w = atom t' w' :=
  unique_atoms fun x => le_antisymm (h'.maximal h.toRealizes x) (h.maximal h'.toRealizes x)

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
