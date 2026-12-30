import Mettapedia.Combinatorics.WitnessRigidity.CrossReadReader

/-!
# Two injective pieces for a forbidden single intersection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : I → Option Bool}
variable {X : Finset (I → Option Bool)} {b : Bool}

/-- The two colors represent disjoint sets. At a site of T a cross
between members of X cannot have its only intersection there. -/
def Avoid (T : Finset I) (X : Finset (I → Option Bool)) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ i ∈ T, x i = some true → y i = some false →
    ∃ j, j ≠ i ∧ x j = some true ∧ y j = some false

def Lives (S : Finset I) (X : Finset (I → Option Bool)) :=
  ∀ x ∈ X, ∀ i, i ∉ S → x i = none

/-- A neutral word can be used on either side where its colored lift is absent. -/
def part (X : Finset (I → Option Bool)) (i : I) (b : Bool) :=
  X.filter fun x => x i = some b ∨ (x i = none ∧ Function.update x i (some b) ∉ X)

def drop (i : I) (x : I → Option Bool) := Function.update x i none

def piece (X : Finset (I → Option Bool)) (i : I) (b : Bool) :=
  (part X i b).image (drop i)

theorem drop_eq (hi : j ≠ i) : drop i x j = x j := Function.update_of_ne hi _ _

theorem neutral (h : x ∈ part X i b) (hx : x i ≠ none) : x i = some b :=
  (mem_filter.mp h).2.resolve_right fun he => hx he.1

theorem clash (h : x ∈ part X i b) (h' : y ∈ part X i b) (hx : x i = none)
    (hy : y i ≠ none) (he : drop i x = drop i y) : False := by
  have hh : Function.update x i (some b) = y := by
    funext j
    by_cases hj : j = i
    · simpa only [hj,Function.update_self] using (neutral h' hy).symm
    rw [Function.update_of_ne hj,← drop_eq (x := x) hj,he,drop_eq hj]
  have h₀ := (mem_filter.mp h).2.resolve_left (by simp [hx])
  exact h₀.2 (hh.symm ▸ (mem_filter.mp h').1)

theorem piece_card (X : Finset (I → Option Bool)) (i : I) (b : Bool) :
    (piece X i b).card = (part X i b).card := by
  refine card_image_iff.mpr ?_
  intro x hx y hy he
  funext j
  by_cases hj : j = i
  · subst j
    by_cases h : x i = none <;> by_cases k : y i = none
    · exact h.trans k.symm
    · exact (clash hx hy h k he).elim
    · exact (clash hy hx k h he.symm).elim
    · exact (neutral hx h).trans (neutral hy k).symm
  exact (drop_eq hj).symm.trans ((congrFun he j).trans (drop_eq hj))

theorem Avoid.cover (hv : Avoid (insert i T) X) :
    X.card ≤ (piece X i true).card + (piece X i false).card := by
  rw [piece_card,piece_card]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  cases h : x i with
  | some b =>
    cases b
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,.inl h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,.inl h⟩)
  | none =>
    by_cases ht : Function.update x i (some true) ∈ X
    · refine mem_union_right _ (mem_filter.mpr ⟨hx,.inr ⟨h,fun hf => ?_⟩⟩)
      obtain ⟨j,hj,he,hf⟩ := hv _ ht _ hf i (mem_insert_self _ _)
        (Function.update_self ..) (Function.update_self ..)
      simp only [Function.update_of_ne hj] at he hf
      simp [he] at hf
    exact mem_union_left _ (mem_filter.mpr ⟨hx,.inr ⟨h,ht⟩⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
