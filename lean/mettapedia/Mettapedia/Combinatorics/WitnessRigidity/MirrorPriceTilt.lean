import Mettapedia.Combinatorics.WitnessRigidity.MirrorPricePacking

/-!
# Tilting prices by one row bit and one column bit

The charge at a cell is multiplied by the number of matches with a
prescribed orientation of a coordinate. This is a joint test on both
observers. Their values swap under each other reflection.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
open Finset
open scoped Classical

variable {I X : Type*}

noncomputable section

structure Chart (I X : Type*) where
  board : Finset X
  part : I → Finset X
  flip : I → X → X
  row : I → X → Bool
  col : I → X → Bool
  sub : ∀ i, part i ⊆ board
  disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  closed : ∀ i, ∀ x ∈ part i, flip i x ∈ part i
  inv : ∀ i, ∀ x ∈ part i, flip i (flip i x) = x
  legal : ∀ i, ∀ x ∈ part i, row i x ≠ col i x
  swap : ∀ i j, j ≠ i → ∀ x ∈ part j, row i (flip j x) = col i x ∧ col i (flip j x) = row i x

variable (C : Chart I X) (w : X → ℕ)

def tilt (i : I) (b : Bool) (x : X) :=
  (if C.row i x = b then w x else 0) + if C.col i x ≠ b then w x else 0

def side (i : I) (b : Bool) := ∑ x ∈ C.part i with C.row i x = b, w x

def total (i : I) := ∑ x ∈ C.part i, w x

theorem sides (i : I) : side C w i true + side C w i false = total C w i := by
  simpa [side,total] using sum_filter_add_sum_filter_not (C.part i) (fun x => C.row i x = true) w

theorem selected (i : I) (b : Bool) :
    ∑ x ∈ C.part i, tilt C w i b x = 2 * side C w i b := by
  rw [side,sum_filter,two_mul,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have h := C.legal i x hx
  unfold tilt
  cases b <;> cases h₁ : C.row i x <;> cases h₂ : C.col i x <;> simp_all

theorem cancel (i : I) (b : Bool)
    (same : ∀ j, ∀ x ∈ C.part j, w (C.flip j x) = w x) :
    ∀ j, j ≠ i → ∀ x ∈ C.part j, w x + w (C.flip j x) =
      tilt C w i b x + tilt C w i b (C.flip j x) := by
  intro j hj x hx
  obtain ⟨r,c⟩ := C.swap i j hj x hx
  simp only [tilt,r,c,same j x hx]
  cases b <;> cases C.row i x <;> cases C.col i x <;> simp

/-- Twice either side, plus the ordinary cost of all other directions. -/
theorem bound [Fintype I] (i : I) (b : Bool)
    (same : ∀ j, ∀ x ∈ C.part j, w (C.flip j x) = w x) :
    (∑ j, total C w j) + 2 * side C w i b ≤
      (∑ x ∈ C.board, tilt C w i b x) + total C w i := by
  have t := one C.board C.part w (tilt C w i b) C.sub C.disjoint i C.flip
    C.closed C.inv (cancel C w i b same)
  rw [selected] at t
  exact t

end

end Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
