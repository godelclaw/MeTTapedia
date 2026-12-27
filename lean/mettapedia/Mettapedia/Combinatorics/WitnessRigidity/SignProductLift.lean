import Mettapedia.Combinatorics.WitnessRigidity.SignProductBlocks
import Mathlib.Tactic.FieldSimp

/-!
# Lifting any nonvanishing rational point of the cubic to a block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

def lift (r : ℚ) (x : Word) : Block :=
  !![r, r, r; 1, x 0 / x 4, x 3 / x 2; x 1 * x 2 / x 3, x 2, x 4]

def Good (x : Word) := F x = 0 ∧ ∀ i, x i ≠ 0

theorem Good.lift_letter {x : Word} (ok : Good x) (r : ℚ) : letter (lift r x) = r • x := by
  obtain ⟨eq,nz⟩ := ok
  have abc := sub_eq_zero.mp eq
  have h₂ := nz 2
  have h₃ := nz 3
  have h₄ := nz 4
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change r * (x 0 / x 4) * x 4 = r * x 0
    field_simp
  · change r * (x 3 / x 2) * (x 1 * x 2 / x 3) = r * x 1
    field_simp
  · change r * 1 * x 2 = r * x 2
    rw [mul_one]
  · change r * (x 3 / x 2) * x 2 = r * x 3
    field_simp
  · change r * 1 * x 4 = r * x 4
    rw [mul_one]
  change r * (x 0 / x 4) * (x 1 * x 2 / x 3) = r * x 5
  change x 0 * x 1 * x 2 = x 3 * x 4 * x 5 at abc
  field_simp
  calc
    _ = r * (x 0 * x 1 * x 2) := by ring
    _ = _ := by rw [abc]; ring

theorem Good.support {x : Word} (ok : Good x) {r : ℚ} (ne : r ≠ 0) (i j : Fin 3) :
    lift r x i j ≠ 0 := by
  have h := ok.2
  fin_cases i <;> fin_cases j <;> simp [lift, ne, h]

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
