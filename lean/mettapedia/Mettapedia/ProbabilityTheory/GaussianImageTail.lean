import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Squared norm of a linear observation of a Gaussian

Use orthogonal projection to lose only the rank of the observation in
an exponential tail bound. This includes singular reductions and does
not charge any dimension for invisible input coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Module ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Mettapedia.ProbabilityTheory.GaussianImageTail

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem real_moment {t : ℝ} (_ht : 2*t < 1) :
    ∫ x, exp (t * x^2) ∂gaussianReal 0 1 = √(1/(1-2*t)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hi (x : ℝ) : gaussianPDFReal 0 1 x • exp (t * x^2) =
      (√(2*π))⁻¹ * exp (-(1/2-t) * x^2) := by
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
      ← exp_add]
    ring_nf
  simp_rw [hi]
  rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_mul (by positivity)]
  congr 1
  have hp := Real.pi_pos
  field_simp

theorem moment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {t : ℝ} (ht : 2*t < 1) :
    ∫ x, exp (t * ‖x‖^2) ∂stdGaussian E = (√(1/(1-2*t)))^(finrank ℝ E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  rw [← stdGaussian_map e.symm, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [LinearIsometryEquiv.norm_map]
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => exp (t * x^2))]
  simp [real_moment ht]

theorem map_projection (K : Submodule ℝ E) :
    (stdGaussian E).map K.orthogonalProjectionOnto = stdGaussian K := by
  refine Measure.ext_of_charFun ?_
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have he (x : E) : ⟪K.orthogonalProjectionOnto x, t⟫ = ⟪x, (t : E)⟫ := by
    change ⟪K.starProjection x, (t : E)⟫ = _
    rw [K.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr t.property]
  simp_rw [he]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]
  rfl


theorem projected_moment (K : Submodule ℝ E) {t : ℝ} (ht : 2*t < 1) :
    ∫ x, exp (t * ‖K.starProjection x‖^2) ∂stdGaussian E =
      (√(1/(1-2*t)))^(finrank ℝ K) := by
  rw [← moment K ht, ← map_projection K, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem image_moment (L : E →ₗ[ℝ] F) {d θ : ℝ}
    (hL : ∀ x, ‖L x‖^2 ≤ d * ‖x‖^2) (hθ : 0 ≤ θ) (ht : 2*(θ*d) < 1) :
    Integrable (fun x => exp (θ * ‖L x‖^2)) (stdGaussian E) ∧
    ∫ x, exp (θ * ‖L x‖^2) ∂stdGaussian E ≤
      (√(1/(1-2*(θ*d))))^(finrank ℝ L.range) := by
  let K := L.kerᗮ
  have hp := projected_moment K ht
  have hi : Integrable (fun x => exp (θ*d * ‖K.starProjection x‖^2)) (stdGaussian E) := by
    by_contra h
    rw [integral_undef h] at hp
    have := sub_pos.mpr ht
    exact (ne_of_lt (by positivity)) hp
  have hm (x : E) : exp (θ * ‖L x‖^2) ≤ exp (θ*d * ‖K.starProjection x‖^2) := by
    rw [exp_le_exp, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hθ
    have he : L (K.starProjection x) = L x := by
      have hh := LinearMap.mem_ker.mp (L.ker.starProjection_apply_mem x)
      simp [K, Submodule.starProjection_orthogonal, hh]
    exact (congrArg (fun y => ‖y‖^2) he.symm).le.trans (hL _)
  have hc := L.continuous_of_finiteDimensional
  have hg : Integrable (fun x => exp (θ * ‖L x‖^2)) (stdGaussian E) := by
    refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hm x
  have hf : finrank ℝ L.range = finrank ℝ K :=
    Nat.add_right_cancel (L.finrank_range_add_finrank_ker.trans
      ((L.ker.finrank_add_finrank_orthogonal.symm).trans (Nat.add_comm _ _)))
  rw [hf, ← hp]
  exact ⟨hg, integral_mono hg hi hm⟩

theorem tail (L : E →ₗ[ℝ] F) {d θ : ℝ}
    (hL : ∀ x, ‖L x‖^2 ≤ d * ‖x‖^2) (hθ : 0 ≤ θ) (ht : 2*(θ*d) < 1) (r : ℝ) :
    (stdGaussian E).real {x | r ≤ ‖L x‖^2} ≤
      (√(1/(1-2*(θ*d))))^(finrank ℝ L.range) * exp (-θ*r) := by
  obtain ⟨hi,hm⟩ := image_moment L hL hθ ht
  have hh := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (exp_pos _).le) hi (exp (θ*r))
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le)
    (hh.trans hm)
  exact fun _ hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hθ)

end Mettapedia.ProbabilityTheory.GaussianImageTail
