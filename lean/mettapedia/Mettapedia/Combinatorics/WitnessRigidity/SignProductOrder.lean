import Mettapedia.Combinatorics.WitnessRigidity.SignProductCubic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin

/-!
# The six coordinates enumerate the symmetric group with its actual sign
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

open Equiv

def order : Fin 6 → Perm :=
  ![1,swap 0 1 * swap 1 2, swap 1 2 * swap 0 1,swap 1 2,swap 0 1,swap 0 2]

def parity (σ : Perm) : ℚ := ((Equiv.Perm.sign σ : ℤ) : ℚ)

def weight (A : Block) (σ : Perm) : ℚ := ∏ i, A i (σ i)

theorem order_bijective : Function.Bijective order := by
  apply (Fintype.bijective_iff_injective_and_card order).mpr
  constructor
  · have key : ∀ i j, order i 0 = order j 0 → order i 1 = order j 1 → i = j := by
      decide +revert
    exact fun i j h => key i j (congrArg (fun σ : Perm => σ 0) h)
      (congrArg (fun σ : Perm => σ 1) h)
  simp only [Perm,Fintype.card_perm,Fintype.card_fin]
  decide

theorem order_sign (i : Fin 6) : parity (order i) = sign i := by
  fin_cases i <;> norm_num [parity,order,sign,Equiv.Perm.sign_swap', show (1 : Fin 3) ≠ 2 by decide,
    show (0 : Fin 3) ≠ 2 by decide]

theorem order_weight (A : Block) (i : Fin 6) : weight A (order i) = letter A i := by
  unfold weight
  rw [Fin.prod_univ_three]
  fin_cases i <;> rfl

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
