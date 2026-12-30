import Mettapedia.Combinatorics.WitnessRigidity.CrossReadReader

/-!
# One step of compression preserving exact cross intersections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

abbrev Pair (I : Type) := I → Option Bool

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

def Same (S : Finset I) (x y : Pair I) := ∀ j ∈ S, x j = y j

def Twin (X : Finset (Pair I)) (S : Finset I) (i : I) (x : Pair I) :=
  ∃ y ∈ X, Same S x y ∧ y i = some false

def letter (X : Finset (Pair I)) (S : Finset I) (i : I) (x : Pair I) :=
  if Twin X S i x then x i else if x i = some true then none else some false

theorem Same.twin (h : Same S x y) (X : Finset (Pair I)) (i : I) :
    Twin X S i x → Twin X S i y := by
  rintro ⟨z,hz,he,hf⟩
  exact ⟨z,hz,fun j hj => (h j hj).symm.trans (he j hj),hf⟩

theorem own (h : x ∈ X) (he : x i = some false) :
    Twin X S i x := ⟨x,h,fun _ _ => rfl,he⟩

theorem colored (h : letter X S i x = some true) :
    x i = some true ∧ Twin X S i x := by
  unfold letter at h
  split_ifs at h <;> simp_all

theorem no_cross (hy : y ∈ X) (h : letter X S i x = letter X S i y)
    (hx : x i = some true) : y i ≠ some false := by
  intro he
  simp [letter,own (S := S) hy he,he,hx] at h

theorem recover (hx : x ∈ X) (hy : y ∈ X) (he : Same S x y)
    (hl : letter X S i x = letter X S i y) : x i = y i := by
  by_cases ht : Twin X S i x
  · simpa only [letter,ite_eq_left ht,ite_eq_left (he.twin X i ht)] using hl
  have hn : ¬ Twin X S i y := fun h =>
    ht (Same.twin (x := y) (y := x) (S := S) (fun j hj => (he j hj).symm) X i h)
  have nx := mt (own (S := S) (i := i) hx) ht
  have ny := mt (own (S := S) (i := i) hy) hn
  simp only [letter,ite_eq_right ht,ite_eq_right hn] at hl
  cases h₁ : x i with
  | none => cases h₂ : y i with
    | none => rfl
    | some b => cases b <;> simp_all
  | some b => cases b <;> cases h₂ : y i <;> simp_all

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
