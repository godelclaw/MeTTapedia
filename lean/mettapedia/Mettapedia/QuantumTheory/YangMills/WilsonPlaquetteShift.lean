import Mettapedia.QuantumTheory.YangMills.MaxwellRank
import Mettapedia.ProbabilityTheory.GaussianTrace

/-!
# Single-plaquette correction in a constrained Maxwell history

Work in orthonormal Gaussian coordinates consisting of one fine curl
per real color and any number of auxiliary coordinates. Hold the output
curl fixed at zero. The estimate for the mean fine variance needs no
formula for the linear measurement and no lower bound for its singular
values. The trace of the quartic Hessian gives the three-color factor.

These are free covariance and Taylor coefficient calculations.
Identifying the stationary lift and comparing nonlinear measures require
further arguments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Module ProbabilityTheory
open Mettapedia.ProbabilityTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonPlaquetteShift
open CenteredConnectors SU2CenteredBlock MaxwellRank

/-- Contract the Hessian of the quartic against three independent colors
with common variance v, including the factor one half from log det. -/
theorem quartic_trace (α v : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    α / 2 * (∑ i, v * (‖y‖ ^ 2 + 2 * (y i) ^ 2)) =
      (5 * α * v) * (‖y‖ ^ 2 / 2) := by
  have he : ∑ i, (y i) ^ 2 = ‖y‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, he]
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n : Axis → ℕ) [∀ i, NeZero (n i)] (N : ℕ) [NeZero N]
    (I : (curl (unit (fun i => N * n i))).range →ₗᵢ[ℝ] E)
    (m : E →ₗ[ℝ] (curl (unit n)).range)

/-- Averaged over the six unoriented faces per site in the fine box. -/
def variance : ℝ :=
  (∫ x, ‖I.toLinearMap.range.starProjection (m.ker.starProjection x)‖ ^ 2 ∂stdGaussian E) /
    (6 * (N : ℝ) ^ 4 * (∏ i, (n i : ℝ)))

theorem variance_bounds :
    (1 - 1 / (N : ℝ) ^ 4) / 2 ≤ variance n N I m ∧ variance n N I m ≤ 1 / 2 := by
  have h := GaussianTrace.bounds I.toLinearMap.range m
  have hi : Function.Injective I.toLinearMap := I.injective
  have hv : 0 < ∏ i, n i := Finset.prod_pos fun i _ => NeZero.pos _
  have hN : 0 < N := NeZero.pos N
  have hf : 0 < N ^ 4 * ∏ i, n i := mul_pos (pow_pos hN _) hv
  have hp : (∏ i, N * n i) = N ^ 4 * ∏ i, n i := by
    simp [Finset.prod_mul_distrib]
  rw [LinearMap.finrank_range_of_inj hi, box_dimension, box_dimension, hp] at h
  simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ N ^ 4 * ∏ i, n i from hf),
    Nat.cast_sub (show 1 ≤ ∏ i, n i from hv), Nat.cast_pow, Nat.cast_prod, Nat.cast_one,
    Nat.cast_ofNat] at h
  have hV : 0 < ∏ i, (n i : ℝ) := by exact_mod_cast hv
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 < 6 * (N : ℝ) ^ 4 * ∏ i, (n i : ℝ) := mul_pos (by positivity) hV
  unfold variance
  rw [GaussianTrace.projected, le_div_iff₀ hd, div_le_iff₀ hd]
  refine ⟨le_trans ?_ h.1, le_trans h.2 ?_⟩
  · field_simp [hN'.ne']
    linarith
  · linarith

/-- Error in replacing the quadratic coefficient by its infinite
dilation value, for either sign of the microscopic quartic. -/
theorem shift_error (α ℓ : ℝ) :
    |(ℓ + 5 * α * variance n N I m) - (ℓ + 5 * α / 2)| ≤ 5 * |α| / (2 * (N : ℝ) ^ 4) := by
  obtain ⟨hl,hu⟩ := variance_bounds n N I m
  rw [show (ℓ + 5 * α * variance n N I m) - (ℓ + 5 * α / 2) =
    5 * α * (variance n N I m - 1 / 2) by ring, abs_mul, abs_mul, abs_of_nonpos
    (sub_nonpos.mpr hu), abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  apply le_trans (b := 5 * |α| * (1 / (N : ℝ) ^ 4 / 2))
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact le_of_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.WilsonPlaquetteShift
