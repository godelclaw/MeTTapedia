import Mettapedia.Combinatorics.WitnessRigidity.SignProductAlphabet

/-!
# A nine-term identity with two different local lines
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

theorem sum_nine (f : Fin 9 → ℚ) : ∑ i, f i =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

/-- The arithmetic is independent of the particular coordinates used. -/
theorem polynomial (a b c d s t u z e : ℚ) :
    (-1/4 * (a-s)) * (b+t) * (c+u) * (d+z) +
    ((1/4 * (a+s)) * (b+t) * (c-u) * (d-z) +
    ((1/4 * (a+s)) * (b-t) * (c+u) * (d-z) +
    ((-1/4 * (a-s)) * (b-t) * (c-u) * (d+z) +
    ((1/2 * a) * (b+t) * (c+u) * d +
    ((1/2 * a) * (b-t) * (c-u) * d +
    ((-1 * a) * b * c * (d-z) +
    ((-1/2 * (e+s)) * b * c * d +
     (1/2 * (e-s)) * b * c * d))))))) = s*t*u*z := by
  ring

theorem identity : Identity exampleMatrix := by
  apply identity_iff.mpr
  intro i j k l
  simp only [Pi.one_apply,one_mul,read_matrix,scale,ite_true,ite_false,show (1:Fin 4) ≠ 0 by decide,
    show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide,
    Pi.smul_apply,smul_eq_mul]
  rw [sum_nine]
  exact polynomial (w i) (w j) (w k) (w l) (sign i) (sign j) (sign k) (sign l) (v i)

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
