import Mettapedia.Combinatorics.WitnessRigidity.QuantileBreaks

/-!
# Two unary observations detect failure of a lattice constraint

No bounds, complements or enumeration of all tuples are required in the algebraic part.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable [∀ i, LinearOrder (A i)]

structure Stable (R : (∀ i, A i) → Prop) : Prop where
  meet : ∀ x, R x → ∀ y, R y → R (x ⊓ y)
  join : ∀ x, R x → ∀ y, R y → R (x ⊔ y)

variable {R : (∀ i, A i) → Prop}

/-- For each pair, the high answer at i can coexist with the low answer at j.
Taking meets over j and then joins over i assembles the proposed tuple. -/
theorem Stable.assemble [Fintype I] (h : Stable R) (hne : ∃ y, R y) (x : ∀ i, A i)
    (hxy : ∀ i j, ∃ y, R y ∧ x i ≤ y i ∧ y j ≤ x j) : R x := by
  cases isEmpty_or_nonempty I with
  | inl hem =>
    obtain ⟨y,hy⟩ := hne
    exact (show y = x from funext (fun i => isEmptyElim i)) ▸ hy
  | inr hne =>
    choose f hf hi hj using hxy
    let g (i : I) := univ.inf' univ_nonempty (f i)
    have hg (i : I) : R (g i) := inf'_induction _ _ h.meet (fun j _ => hf i j)
    have hle (i : I) : g i ≤ x :=
      fun j => ((inf'_le (f i) (mem_univ j)) j).trans (hj i j)
    have hge (i : I) : x i ≤ g i i := by
      exact inf'_induction (p := fun (v : ∀ i, A i) => x i ≤ v i) univ_nonempty (f i)
        (fun _ ha _ hb => le_inf ha hb) (fun j _ => hi i j)
    have he : univ.sup' univ_nonempty g = x :=
      le_antisymm (sup'_le _ _ (fun i _ => hle i))
        fun i => (hge i).trans (le_sup' g (mem_univ i) i)
    rw [← he]
    exact sup'_induction _ _ h.join (fun i _ => hg i)

/-- The complementary implication has one lower and one strict upper cut. -/
theorem Stable.separate [Fintype I] (h : Stable R) (hne : ∃ y, R y) (x : ∀ i, A i)
    (hx : ¬ R x) : ∃ i j, ∀ y, R y → y j ≤ x j → y i < x i := by
  by_contra hn
  apply hx
  apply h.assemble hne x
  intro i j
  by_contra hno
  exact hn ⟨i,j,fun y hy hj => lt_of_not_ge (fun hi => hno ⟨y,hy,hi,hj⟩)⟩

theorem Stable.iff_cuts [Fintype I] (h : Stable R) (hne : ∃ y, R y) (x : ∀ i, A i) :
    R x ↔ ∀ i j, ∃ y, R y ∧ x i ≤ y i ∧ y j ≤ x j :=
  ⟨fun hx _ _ => ⟨x,hx,le_rfl,le_rfl⟩,h.assemble hne x⟩

/-- Each implication between row events must hold in mass. -/
def Respects [∀ i, Fintype (A i)] (R : (∀ i, A i) → Prop) (μ : ∀ i, A i → M) :=
  ∀ (i : I) (a : A i) (j : I) (b : A j),
    (∀ y, R y → y j ≤ b → y i < a) →
    ∑ y with y ≤ b, μ j y ≤ ∑ y with y < a, μ i y

theorem Realizes.respects [∀ i, Fintype (A i)] {μ : ∀ i, A i → M} {m : M}
    {s : Finset Ω} {w : Ω → M} {f : Ω → ∀ i, A i}
    (h : Realizes s w f μ m) (hr : ∀ z ∈ s, 0 < w z → R (f z)) :
    Respects R μ := by
  intro i a j b himp
  rw [h.event j,h.event i]
  let p := s.filter (fun z => f z j ≤ b)
  rw [← sum_filter_of_ne (s := p) (p := fun z => 0 < w z)
    (fun z hz hn => (h.nn z (mem_filter.mp hz).1).lt_of_ne hn.symm)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    obtain ⟨hz,hle⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,himp _ (hr z hz hp) hle⟩
  · exact fun z hz _ => h.nn z (mem_filter.mp hz).1

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
