import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.InterpolationPair

/-!
# Finite exponential means with fractional weights and slack
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

theorem tangent (x y : ℝ) : exp y * (1 + (x-y)) ≤ exp x := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (exp_pos y).le
  rwa [add_comm (x-y) 1,← exp_add,show y+(x-y)=x by ring] at he

theorem weighted (hw : ∀ j ∈ S, 0 ≤ w j) (hs : ∑ j ∈ S, w j ≤ 1) (f : J → ℝ) :
    exp (∑ j ∈ S, w j * f j) ≤ (1-∑ j ∈ S, w j) + ∑ j ∈ S, w j * exp (f j) := by
  let t := ∑ j ∈ S, w j * f j
  have he (j) (hj : j ∈ S) :
      exp t * ((w j)*(1-t) + w j*f j) ≤ w j * exp (f j) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tangent (f j) t) (hw j hj))
    ring
  have hh := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,← sum_mul] at hh
  have hz := mul_le_mul_of_nonneg_left (tangent 0 t) (sub_nonneg.mpr hs)
  rw [exp_zero,mul_one] at hz
  change exp t * (_ + t) ≤ _ at hh
  change exp t ≤ _
  linarith only [hh,hz]

variable [Fintype X] [Nonempty X]

def free (f : X → ℝ) := log (𝔼 x, exp (f x))

theorem exp_free (f : X → ℝ) : exp (free f) = 𝔼 x, exp (f x) :=
  exp_log (expect_pos (fun _ _ => exp_pos _) univ_nonempty)

theorem free_const (r : ℝ) : free (fun _ : X => r) = r := by
  simp [free]

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
