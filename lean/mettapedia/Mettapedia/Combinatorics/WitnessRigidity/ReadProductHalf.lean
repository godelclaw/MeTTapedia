import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductCondition

/-!
# A halving step for the sharp finite exponential mean bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {X I Z : Type*} [Fintype X] [Nonempty X] {f : X → ℝ} {a b c t : ℝ}

theorem exp_chord (h : |t-a| ≤ c/2) :
    exp t ≤ 2 * exp (c^2/32) * exp (a/2) * exp (t/2) - exp a := by
  have hh : ((t-a)/2)^2 / 2 ≤ c^2/32 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hu
    linarith
  have he := (cosh_le_exp_half_sq ((t-a)/2)).trans (exp_le_exp.mpr hh)
  have ht := mul_le_mul_of_nonneg_right he (exp_pos (a/2 + t/2)).le
  rw [cosh_eq,exp_add] at ht
  have h₁ : exp ((t-a)/2) * (exp (a/2) * exp (t/2)) = exp t := by
    rw [← exp_add,← exp_add];congr 1;ring
  have h₂ : exp (-((t-a)/2)) * (exp (a/2) * exp (t/2)) = exp a := by
    rw [← exp_add,← exp_add];congr 1;ring
  linarith only [ht,h₁,h₂]

theorem half_mean (h : ∀ x, |f x-a| ≤ c/2) :
    free f ≤ 2 * free (fun x => f x / 2) + c^2 / 16 := by
  have he := expect_le_expect (s := univ) (fun x _ => exp_chord (h x))
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,← exp_free (fun x => f x / 2)] at he
  let m := free (fun x => f x / 2)
  have hs : (exp (a/2))^2 = exp a := by rw [sq,← exp_add,add_halves]
  have hl : exp (2*m + c^2/16) = (exp (c^2/32) * exp m)^2 := by
    rw [← exp_add (c^2/32) m,sq (exp _),← exp_add];congr 1;ring
  apply exp_le_exp.mp
  rw [exp_free,hl]
  change _ ≤ 2 * exp (c^2/32) * exp (a/2) * exp m - exp a at he
  linarith only [he,hs,sq_nonneg (exp (a/2)-exp (c^2/32)*exp m)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
