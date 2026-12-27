import Mettapedia.Combinatorics.WitnessRigidity.DynamicCover

/-!
# A finite Ferrers relation is a single integer comparison
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

abbrev Test (X Y : Type*) := X → Y → Prop

def single (F : Test X Y) :=
  ∃ (L : X → ℤ) (R : Y → ℤ), ∀ x y, F x y ↔ R y ≤ L x

def ferrers (F : Test X Y) :=
  ∀ x z y w, F x y → F z w → F x w ∨ F z y

variable {F : Test X Y}

theorem ordered {T : Type*} [LinearOrder T] {L : X → T} {R : Y → T}
    (h : ∀ x y, F x y ↔ R y ≤ L x) : ferrers F := by
  intro x z y w a b
  rcases le_total (L x) (L z) with e|e
  · exact Or.inr ((h z y).mpr (((h x y).mp a).trans e))
  exact Or.inl ((h x w).mpr (((h z w).mp b).trans e))

theorem single.nested (h : single F) : ferrers F := by
  obtain ⟨_,_,p⟩ := h
  exact ordered p

/-- Count rows inside a row and rows missing a column. Only one
input alphabet needs to be finite. -/
theorem ferrers.ranks [Fintype X] (h : ferrers F) :
    ∃ (L : X → ℕ) (R : Y → ℕ), (∀ x, L x ≤ Fintype.card X) ∧
      (∀ y, R y ≤ Fintype.card X) ∧ ∀ x y, F x y ↔ R y < L x := by
  let A (x : X) := univ.filter (fun z => ∀ y, F z y → F x y)
  let B (y : Y) := univ.filter (fun z => ¬ F z y)
  refine ⟨fun x => #(A x),fun y => #(B y),fun _ => card_le_univ _,fun _ => card_le_univ _,?_⟩
  intro x y
  constructor
  · intro yes
    have sub : B y ⊆ A x := by
      intro z hz
      have n := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,fun w e => (h x z y w yes e).resolve_right n⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x,by simp [A],by simp [B,yes]⟩)
  intro less
  by_contra no
  have sub : A x ⊆ B y := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,fun e => no ((mem_filter.mp hz).2 y e)⟩
  exact (not_le_of_gt less) (card_le_card sub)

theorem ferrers.single [Fintype X] (h : ferrers F) : single F := by
  obtain ⟨L,R,_,_,t⟩ := h.ranks
  refine ⟨fun x => L x,fun y => (R y : ℤ) + 1,fun x y => ?_⟩
  change F x y ↔ (R y : ℤ) + 1 ≤ L x
  rw [t]
  omega

theorem single_iff [Fintype X] : single F ↔ ferrers F :=
  ⟨single.nested,ferrers.single⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
