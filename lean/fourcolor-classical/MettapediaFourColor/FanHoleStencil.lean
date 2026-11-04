import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Exact local incidence changes for pentagonal and hexagonal fan fillings

A fan at boundary vertex zero adds the diagonals to positions 2 through
size-2. Removing the centre subtracts one incidence at every boundary
vertex. The resulting parity stencil flips three consecutive positions
for a pentagon and the two neighbours of the root for a hexagon.
These are incidence statements; native sphere preservation is separate.
-/

namespace FourColor.FanHoleStencil

def size (hexagon : Bool) : ℕ := if hexagon then 6 else 5

instance (hexagon : Bool) : NeZero (size hexagon) :=
  ⟨by cases hexagon <;> decide⟩

def diagonalEnds (hexagon : Bool) : Finset (Fin (size hexagon)) :=
  Finset.univ.filter fun i => 2 ≤ i.val ∧ i.val + 1 < size hexagon

def addedDegree (hexagon : Bool) (v : Fin (size hexagon)) : ℕ :=
  ((diagonalEnds hexagon).filter fun i => v = 0 ∨ v = i).card

def affected (hexagon : Bool) (v : Fin (size hexagon)) : Prop :=
  v = 1 ∨ v.val + 1 = size hexagon ∨ (hexagon = false ∧ v = 0)

instance (hexagon : Bool) (v : Fin (size hexagon)) : Decidable (affected hexagon v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem diagonal_count (hexagon : Bool) :
    (diagonalEnds hexagon).card + 3 = size hexagon := by
  cases hexagon <;> decide +kernel

theorem root_degree (hexagon : Bool) : addedDegree hexagon 0 + 3 = size hexagon := by
  cases hexagon <;> decide +kernel

theorem incidence_parity (hexagon : Bool) (v : Fin (size hexagon)) :
    (addedDegree hexagon v + 1) % 2 = if affected hexagon v then 1 else 0 := by
  cases hexagon <;> revert v <;> decide +kernel

theorem degree_parity (hexagon : Bool) (v : Fin (size hexagon)) (before after : ℕ)
    (incidences : after + 1 = before + addedDegree hexagon v) :
    after % 2 = (before + if affected hexagon v then 1 else 0) % 2 := by
  have localParity := incidence_parity hexagon v
  omega

theorem affected_count (hexagon : Bool) :
    (Finset.univ.filter (affected hexagon)).card = if hexagon then 2 else 3 := by
  cases hexagon <;> decide +kernel

end FourColor.FanHoleStencil
