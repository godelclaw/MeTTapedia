import Mettapedia.Combinatorics.WitnessRigidity.SignFiveConstruction

/-!
# An identity in ten rational variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignFive
open Finset SignProduct
open scoped Classical

variable {I : Type*} [Fintype I]

theorem sum_fourteen (f : Fin 14 → ℚ) : ∑ i, f i =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + f 13)))))))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

/-- The identity on five slots holds before substituting the sign coordinates. -/
theorem polynomial (a b c d e s t u y z : ℚ) :
    (-1 * a) * b * c * d * e +
    ((1 * a) * (t + b) * c * d * e +
    ((-1/2 * a) * b * (u + c) * (y + d) * e +
    ((-1/2 * a) * b * (u - c) * (y - d) * e +
    ((1/2 * (s + a)) * b * c * d * (z + e) +
    ((1/2 * (s - a)) * b * c * d * (z - e) +
    ((1/8 * (s + a)) * (t + b) * (u + c) * (y - d) * (z + e) +
    ((1/8 * (s + a)) * (t + b) * (u - c) * (y + d) * (z + e) +
    ((1/8 * (s - a)) * (t - b) * (u + c) * (y + d) * (z + e) +
    ((1/8 * (s - a)) * (t - b) * (u - c) * (y - d) * (z + e) +
    ((1/8 * (s + a)) * (t - b) * (u + c) * (y + d) * (z - e) +
    ((1/8 * (s - a)) * (t + b) * (u + c) * (y - d) * (z - e) +
    ((1/8 * (s - a)) * (t + b) * (u - c) * (y + d) * (z - e) +
    (1/8 * (s + a)) * (t - b) * (u - c) * (y - d) * (z - e))))))))))))) =
    s*t*u*y*z := by
  ring

end Mettapedia.Combinatorics.WitnessRigidity.SignFive
