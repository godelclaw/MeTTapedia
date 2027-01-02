import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianAnalytic
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCompletion

/-!
# Curvature coefficients of the averaged Wilson kinetic reference

The actual repeated Gaussian elimination has a positive diagonal curvature
representation. Its coefficients have no massless denominator: they are
the reciprocals of the product of two cleared diagonal parameters and the
cleared gauge factor. Bounds precede the volume, positive finite depth and
compatible unit Cartan phases.

The coefficients describe the matched Gaussian reference. Identifying a
nonlinear generated density with a controlled completion of this reference,
and bounding locally modified normalized partition functions, are separate
analytic obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticCurvature
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussianNoise
open SU2WilsonAveragedGaussianRemainder SU2WilsonAveragedGaussianPrecision
open SU2WilsonAveragedGaussianAnalytic
open SU2WilsonAveragedTemporal
open Mettapedia.Analysis
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination

/-- A diagonal form on oriented curvature components, pulled back to links.
The diagonal curvature component cancels identically. -/
def curvatureSymbol (d : Fin 4 → ℂ) (C : Fin 4 → Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (fun μ => ∑ ν, C μ ν * star (d ν) * d ν) -
    Matrix.of (fun μ ν => C μ ν * d μ * star (d ν))

/-- The oriented double sum counts each physical curvature component twice. -/
theorem curvatureSymbol_quadratic (d A : Fin 4 → ℂ) (C : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ μ ν, C μ ν = C ν μ) :
    (star A ⬝ᵥ (curvatureSymbol d (fun μ ν => (C μ ν:ℂ)) *ᵥ A)).re =
      (1/2:ℝ)*∑ μ, ∑ ν, C μ ν * ‖d μ*A ν-d ν*A μ‖^2 := by
  have h10 := hC 1 0
  have h20 := hC 2 0
  have h30 := hC 3 0
  have h21 := hC 2 1
  have h31 := hC 3 1
  have h32 := hC 3 2
  norm_num [curvatureSymbol, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.diagonal_apply, h10, h20, h30, h21, h31, h32,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.star_def]
  simp
  ring

/-- Positive curvature coefficients of the actual depth-`j+1` reference. -/
def coefficient (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) : ℝ :=
  (clearedDiagonal n u j ψ μ * clearedDiagonal n u j ψ ν *
    clearedGaugeFactor n u j ψ)⁻¹

lemma coefficient_symm (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    coefficient n u j ψ μ ν = coefficient n u j ψ ν μ := by
  unfold coefficient
  rw [mul_comm (clearedDiagonal n u j ψ μ)]

/-- These constants do not depend on volume, depth, or the compatible phases. -/
theorem coefficient_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    1/278784 ≤ coefficient n u j ψ μ ν ∧
      coefficient n u j ψ μ ν ≤ 138412032 := by
  have hμ := clearedDiagonal_bounds n u hunit hu j ψ μ
  have hν := clearedDiagonal_bounds n u hunit hu j ψ ν
  have ha := clearedGaugeFactor_bounds n u hunit hu j ψ
  have hμ0 : 0 < clearedDiagonal n u j ψ μ := lt_of_lt_of_le (by norm_num) hμ.1
  have hν0 : 0 < clearedDiagonal n u j ψ ν := lt_of_lt_of_le (by norm_num) hν.1
  have ha0 : 0 < clearedGaugeFactor n u j ψ := lt_of_lt_of_le (by norm_num) ha.1
  have hp0 := mul_pos (mul_pos hμ0 hν0) ha0
  have hlo := mul_le_mul (mul_le_mul hμ.1 hν.1 (by norm_num) hμ0.le)
    ha.1 (by norm_num : (0:ℝ) ≤ 1/132) (mul_nonneg hμ0.le hν0.le)
  have hhi := mul_le_mul (mul_le_mul hμ.2 hν.2 hν0.le (by norm_num : (0:ℝ) ≤ 33))
    ha.2 ha0.le (by norm_num : (0:ℝ) ≤ 33*33)
  unfold coefficient
  constructor
  · have h := inv_anti₀ hp0 hhi
    norm_num at h
    simpa only [mul_inv_rev] using h
  · have h := inv_anti₀ (by norm_num : (0:ℝ) < (1/1024)*(1/1024)*(1/132)) hlo
    norm_num at h
    simpa only [mul_inv_rev] using h

/-- The positive curvature representation is exactly the pole-cleared
precision, including a zero covariant gradient. -/
theorem clearedPrecision_eq_curvatureSymbol (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    clearedPrecision n u j ψ =
      curvatureSymbol (modeGradient (fun κ => (u 0 κ)^2) ψ)
        (fun μ ν => (coefficient n u j ψ μ ν : ℂ)) := by
  let h := fun μ => (clearedDiagonal n u j ψ μ : ℂ)
  let a := (clearedGaugeFactor n u j ψ : ℂ)
  let r := (scaledLaplacian n u (j+1) ψ : ℂ)
  let d := modeGradient (fun κ => (u 0 κ)^2) ψ
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
    (lt_of_lt_of_le (by norm_num) (clearedGaugeFactor_bounds n u hunit hu j ψ).1))
  have hh (μ : Fin 4) : h μ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
    (lt_of_lt_of_le (by norm_num) (clearedDiagonal_bounds n u hunit hu j ψ μ).1))
  have hc (μ ν : Fin 4) : (coefficient n u j ψ μ ν : ℂ) = (h μ * h ν * a)⁻¹ := by
    simp only [coefficient, Complex.ofReal_inv, Complex.ofReal_mul, h, a]
  have hs : (∑ ν, star (d ν) * (h ν)⁻¹ * d ν) = r*a := by
    simpa only [Complex.ofReal_mul] using precision_gauge_sum n u hunit hu j ψ
  have hd (μ : Fin 4) : (∑ ν, (coefficient n u j ψ μ ν : ℂ) * star (d ν) * d ν) = r/h μ := by
    simp_rw [hc]
    calc
      _ = ((h μ)⁻¹*a⁻¹) * ∑ ν, star (d ν)*(h ν)⁻¹*d ν := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ν _
        simp only [mul_inv_rev]
        ring
      _ = r/h μ := by rw [hs]; field_simp [ha]
  ext μ ν
  simp only [curvatureSymbol, Matrix.sub_apply, Matrix.of_apply]
  rw [show Matrix.diagonal (fun κ => ∑ ι, (coefficient n u j ψ κ ι : ℂ) *
      star (d ι) * d ι) = Matrix.diagonal (fun κ => r/h κ) by congr 1; funext κ; exact hd κ]
  change Matrix.diagonal (fun κ => r/h κ) μ ν - (d μ/h μ)*a⁻¹*(star (d ν)/h ν) =
    Matrix.diagonal (fun κ => r/h κ) μ ν - (coefficient n u j ψ μ ν : ℂ)*d μ*star (d ν)
  rw [hc]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

def curlEnergy (d A : Fin 4 → ℂ) : ℝ :=
  (1/2:ℝ)*∑ μ, ∑ ν, ‖d μ*A ν-d ν*A μ‖^2

/-- A curvature-energy comparison on every mode, with no gauge fixing and
no infrared counting-metric spectral gap. -/
theorem clearedPrecision_curvature_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (A : Fin 4 → ℂ) :
    (1/278784)*curlEnergy (modeGradient (fun κ => (u 0 κ)^2) ψ) A ≤
      (star A ⬝ᵥ (clearedPrecision n u j ψ *ᵥ A)).re ∧
    (star A ⬝ᵥ (clearedPrecision n u j ψ *ᵥ A)).re ≤
      138412032*curlEnergy (modeGradient (fun κ => (u 0 κ)^2) ψ) A := by
  rw [clearedPrecision_eq_curvatureSymbol n u hunit hu,
    curvatureSymbol_quadratic _ _ _ (coefficient_symm n u j ψ)]
  have hlo := sum_le_sum (s:=univ) (fun μ _ => sum_le_sum (s:=univ)
    (fun ν _ => mul_le_mul_of_nonneg_right (coefficient_bounds n u hunit hu j ψ μ ν).1
      (sq_nonneg ‖modeGradient (fun κ => (u 0 κ)^2) ψ μ*A ν-
        modeGradient (fun κ => (u 0 κ)^2) ψ ν*A μ‖)))
  have hhi := sum_le_sum (s:=univ) (fun μ _ => sum_le_sum (s:=univ)
    (fun ν _ => mul_le_mul_of_nonneg_right (coefficient_bounds n u hunit hu j ψ μ ν).2
      (sq_nonneg ‖modeGradient (fun κ => (u 0 κ)^2) ψ μ*A ν-
        modeGradient (fun κ => (u 0 κ)^2) ψ ν*A μ‖)))
  simp only [←mul_sum] at hlo hhi
  dsimp only [curlEnergy]
  constructor <;> linarith

/-- Exact identification with the actual repeated physical precision. -/
theorem precisionFamily_eq_curvatureSymbol (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient (fun κ => (u 0 κ)^2) ψ ≠ 0) :
    precisionFamily (fun κ => (u 0 κ)^2)
      (diagonalFlow n 4 u j (barePropagator (fun κ => (u (j+1) κ)^2))) ψ =
      curvatureSymbol (modeGradient (fun κ => (u 0 κ)^2) ψ)
        (fun μ ν => (coefficient n u j ψ μ ν : ℂ)) := by
  rw [precisionFamily_eq_cleared n u hunit hu j ψ hd,
    clearedPrecision_eq_curvatureSymbol n u hunit hu]

lemma filter_eq_cycleMean (q : ℕ → ℂ) (hq : ∀ k, q (k+1)^2 = q k) (J : ℕ) :
    DyadicRootAveraging.filter q J = cycleMean (2^J) (q J) := by
  induction J with
  | zero => simp [DyadicRootAveraging.filter_zero, cycleMean_one]
  | succ J ih =>
    let : NeZero ((2:ℕ)^J) := ⟨pow_ne_zero _ (by decide)⟩
    rw [DyadicRootAveraging.filter_succ, ih, pow_succ' (2:ℕ) J,
      cycleMean_double, cycleMean_two, hq J]

lemma filter_eq_one_of_final (q : ℕ → ℂ) (hq : ∀ k, q (k+1)^2 = q k)
    (J : ℕ) (hJ : q J = 1) : DyadicRootAveraging.filter q J = 1 := by
  rw [filter_eq_cycleMean q hq J, hJ]
  simp [cycleMean]

lemma principalMean_one_of_gradient_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient (fun κ => (u 0 κ)^2) ψ = 0) (μ : Fin 4) :
    principalMean n u J ψ μ = 1 := by
  have hf : principalMean n u J ψ μ ≠ 0 := by
    intro h
    have hb := (principalMean_sq_bounds n u hunit hu J ψ μ).1
    rw [h, norm_zero] at hb
    norm_num at hb
  have he : scaledGradient n u J ψ μ = 0 := by
    have h := principalMean_gradient n u hu J ψ μ
    rw [show modeGradient (fun κ => (u 0 κ)^2) ψ μ = 0 from congrFun hd μ] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hf
  have hp : principalPhase n u J ψ μ = 1 := by
    change (2:ℂ)^J*(principalPhase n u J ψ μ-1) = 0 at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num)))
  exact filter_eq_one_of_final (fun k => principalPhase n u k ψ μ) (fun k => principalPhase_square n u hu k ψ μ) J hp

lemma coefficient_one_of_gradient_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient (fun κ => (u 0 κ)^2) ψ = 0) (μ ν : Fin 4) :
    coefficient n u j ψ μ ν = 1 := by
  have hf := principalMean_one_of_gradient_zero n u hunit hu (j+1) ψ hd
  have he (κ : Fin 4) : scaledGradient n u (j+1) ψ κ = 0 := by
    have h := principalMean_gradient n u hu (j+1) ψ κ
    rw [hf, one_mul, show modeGradient (fun ι => (u 0 ι)^2) ψ κ = 0 from congrFun hd κ] at h
    exact h.symm
  simp [coefficient, clearedDiagonal, clearedGaugeFactor, scaledLaplacian, cellFilter, he, hf]

def reciprocalCoefficient (d w : Fin 4 → ℂ) (μ ν : Fin 4) : ℂ :=
  w μ * w ν * (∑ κ, star (d κ)*w κ*d κ)⁻¹

/-- The positive formula agrees with the actual transported parameters
away from the physical zero mode. -/
theorem coefficient_eq_reciprocal (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient (fun κ => (u 0 κ)^2) ψ ≠ 0) (μ ν : Fin 4) :
    (coefficient n u j ψ μ ν : ℂ) =
      reciprocalCoefficient (modeGradient (fun κ => (u 0 κ)^2) ψ)
        (fun κ => (diagonalFlow n 4 u j (barePropagator (fun ι => (u (j+1) ι)^2)) ψ κ)⁻¹) μ ν := by
  have hr : (scaledLaplacian n u (j+1) ψ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scaledLaplacian_pos n u hunit hu (j+1) ψ hd).ne'
  unfold reciprocalCoefficient
  rw [precision_weighted_gauge_sum n u hunit hu j ψ hd]
  simp_rw [diagonalFlow_inverse_fraction n u hunit hu j ψ hd]
  simp only [coefficient, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv_rev,
    div_eq_mul_inv]
  rw [pow_two]
  field_simp [hr]

theorem coefficient_eq_of_phase (n m j : ℕ) (u v : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (hvunit : ∀ k μ, ‖v k μ‖ = 1) (hv : ∀ k μ, (v (k+1) μ)^2 = v k μ)
    (ψ : AddChar (Site 4 n) ℂ) (φ : AddChar (Site 4 m) ℂ)
    (hphase : ∀ μ, (u 0 μ)^2*ψ (step μ) = (v 0 μ)^2*φ (step μ)) (μ ν : Fin 4) :
    coefficient n u j ψ μ ν = coefficient m v j φ μ ν := by
  have hd : modeGradient (fun κ => (u 0 κ)^2) ψ = modeGradient (fun κ => (v 0 κ)^2) φ := by
    funext κ
    exact congrArg (fun z : ℂ => z-1) (hphase κ)
  by_cases hzero : modeGradient (fun κ => (u 0 κ)^2) ψ = 0
  · rw [coefficient_one_of_gradient_zero n u hunit hu j ψ hzero,
      coefficient_one_of_gradient_zero m v hvunit hv j φ (by rw [←hd]; exact hzero)]
  · apply Complex.ofReal_injective
    rw [coefficient_eq_reciprocal n u hunit hu j ψ hzero,
      coefficient_eq_reciprocal m v hvunit hv j φ (by rw [←hd]; exact hzero),
      diagonalFlow_eq_of_phase n m j 4 u v hunit hu hvunit hv ψ φ hphase, hd]

/-- Polarized continuation with no inverse of a massless symbol. -/
def continuedCoefficient (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) : ℂ :=
  (continuedDiagonal n u t j ψ μ * continuedDiagonal n u t j ψ ν *
    continuedGaugeFactor n u t j ψ)⁻¹

lemma continuedCoefficient_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    continuedCoefficient n u 0 j ψ μ ν = (coefficient n u j ψ μ ν : ℂ) := by
  simp only [continuedCoefficient, continuedDiagonal_zero n u hunit hu,
    continuedGaugeFactor_zero n u hunit hu, coefficient, Complex.ofReal_inv,
    Complex.ofReal_mul]

theorem continuedCoefficient_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ι μ ν : Fin 4) {z : ℂ}
    (hz : ‖z‖ ≤ precisionRadius) :
    ‖continuedCoefficient n u (coordinatePerturb ι z) j ψ μ ν‖ ≤ 1107296256 := by
  have hμ := continuedDiagonal_inv_norm_le n u hunit hu j ψ μ ι (hz.trans precisionRadius_le_reference)
  have hν := continuedDiagonal_inv_norm_le n u hunit hu j ψ ν ι (hz.trans precisionRadius_le_reference)
  have ha := continuedGaugeFactor_inv_norm_le n u hunit hu j ψ ι hz
  simp only [continuedCoefficient, mul_inv_rev, norm_mul]
  have hp := mul_le_mul (mul_le_mul ha hν (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 264))
    hμ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 264*2048)
  norm_num at hp ⊢
  simpa only [mul_assoc] using hp

theorem differentiableOn_continuedCoefficient (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ι μ ν : Fin 4) :
    DifferentiableOn ℂ (fun z => continuedCoefficient n u (coordinatePerturb ι z) j ψ μ ν)
      (Metric.ball 0 precisionRadius) := by
  have hpr : Metric.ball (0:ℂ) precisionRadius ⊆ Metric.ball 0 referenceRadius :=
    Metric.ball_subset_ball precisionRadius_le_reference
  have hs : Metric.ball (0:ℂ) precisionRadius ⊆ Metric.ball 0 (1/4) :=
    hpr.trans (Metric.ball_subset_ball (referenceRadius_le_eighth.trans (by norm_num)))
  have hd (κ : Fin 4) :=
    (differentiableOn_continuedDiagonal n u hunit hu j ψ κ ι).mono hs
  have had := (differentiableOn_continuedGaugeFactor n u hunit hu j ψ ι).mono hpr
  have hinv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 precisionRadius))
      (hne : ∀ z ∈ Metric.ball 0 precisionRadius, f z ≠ 0) :
      DifferentiableOn ℂ (fun z => (f z)⁻¹) (Metric.ball 0 precisionRadius) := hf.inv hne
  unfold continuedCoefficient
  refine hinv ((hd μ).mul (hd ν) |>.mul had) ?_
  intro z hz
  have hz' : ‖z‖ ≤ precisionRadius :=
    (show ‖z‖ < precisionRadius by simpa only [Metric.mem_ball, dist_zero_right] using hz).le
  have hn (κ : Fin 4) : continuedDiagonal n u (coordinatePerturb ι z) j ψ κ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (continuedDiagonal_norm_lower n u hunit hu j ψ κ ι
        (hz'.trans (precisionRadius_le_reference.trans (min_le_right _ _)))))
  exact mul_ne_zero (mul_ne_zero (hn μ) (hn ν))
    (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (continuedGaugeFactor_norm_lower n u hunit hu j ψ ι hz')))

/-- All coordinate orders have an explicit bound, independent of depth. -/
theorem continuedCoefficient_iteratedDeriv_bound (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ι μ ν : Fin 4) (k : ℕ) :
    ‖iteratedDeriv k (fun z => continuedCoefficient n u (coordinatePerturb ι z) j ψ μ ν) 0‖ ≤
      (k.factorial : ℝ)*1107296256/(precisionRadius/2)^k :=
  HolomorphicDiskBounds.iteratedDeriv_bound _ precisionRadius_pos
    (differentiableOn_continuedCoefficient n u hunit hu j ψ ι μ ν)
    (fun _ hz => continuedCoefficient_norm_le n u hunit hu j ψ ι μ ν hz) k

open DyadicRootAveraging

lemma continuedCoefficient_one_of_gradient_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ι μ ν : Fin 4) {z : ℂ}
    (hz : ‖z‖ ≤ precisionRadius)
    (hd : continuedCoarseGradient n u (coordinatePerturb ι z) ψ = 0) :
    continuedCoefficient n u (coordinatePerturb ι z) j ψ μ ν = 1 := by
  let t := coordinatePerturb ι z
  let J := j+1
  have he (κ : Fin 4) : continuedLinkGradient n u t J ψ κ = 0 := by
    have hf : continuedMean n u t J ψ κ ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (by norm_num) (continuedMean_norm_lower n u hunit hu J ψ κ ι
        (hz.trans (precisionRadius_le_reference.trans (min_le_left _ _)))).1)
    have h := continuedMean_gradient n u hu t J ψ κ
    rw [show continuedCoarseGradient n u t ψ κ = 0 from congrFun hd κ] at h
    exact (mul_eq_zero.mp h).resolve_left hf
  have hp (κ : Fin 4) : perturbedPhase (fun k => principalPhase n u k ψ κ) (t κ) J = 1 := by
    have h := he κ
    change (2:ℂ)^J*(perturbedPhase (fun k => principalPhase n u k ψ κ) (t κ) J-1) = 0 at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num)))
  have hf (κ : Fin 4) : continuedMean n u t J ψ κ = 1 :=
    filter_eq_one_of_final (perturbedPhase (fun k => principalPhase n u k ψ κ) (t κ))
      (perturbedPhase_square (fun k => principalPhase n u k ψ κ)
        (fun k => principalPhase_square n u hu k ψ κ) (t κ)) J (hp κ)
  have hg (κ : Fin 4) : continuedPartner n u t J ψ κ = 1 := by
    apply filter_eq_one_of_final
    · intro k
      rw [perturbedPhase_square _ (fun k => by rw [inv_pow, principalPhase_square n u hu k ψ κ])]
    · rw [perturbedPhase_reciprocal, hp, inv_one]
  have hr : continuedScaledLaplacian n u t J ψ = 0 := by
    rw [continuedScaledLaplacian_eq_gradientPair n u hunit]
    simp only [he, zero_mul, sum_const_zero]
  dsimp only [J, t] at he hf hg hr
  simp [continuedCoefficient, continuedDiagonal, continuedGaugeFactor, continuedCellFilter,
    he, hf, hg, hr]

theorem continuedCoefficient_eq_reciprocal (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ι μ ν : Fin 4) {z : ℂ}
    (hz : ‖z‖ ≤ precisionRadius) (hzreal : z.re = 0)
    (hr : continuedScaledLaplacian n u (coordinatePerturb ι z) (j+1) ψ ≠ 0) :
    continuedCoefficient n u (coordinatePerturb ι z) j ψ μ ν =
      reciprocalCoefficient (continuedCoarseGradient n u (coordinatePerturb ι z) ψ)
        (fun κ => (continuedParameter n u (coordinatePerturb ι z) j ψ κ)⁻¹) μ ν := by
  let t := coordinatePerturb ι z
  let r := continuedScaledLaplacian n u t (j+1) ψ
  have ht (κ : Fin 4) : (t κ).re = 0 := by
    unfold t coordinatePerturb
    split_ifs
    · exact hzreal
    · rfl
  have hinv (κ : Fin 4) : (continuedParameter n u t j ψ κ)⁻¹ =
      r/continuedDiagonal n u t j ψ κ := by
    rw [continuedParameter_fraction n u t j ψ hr, inv_div]
  have hs : (∑ κ, star (continuedCoarseGradient n u t ψ κ)*
      (continuedParameter n u t j ψ κ)⁻¹*continuedCoarseGradient n u t ψ κ) =
      r^2*continuedGaugeFactor n u t j ψ := by
    simp_rw [hinv, ←continuedCoarsePartner_actual n u hunit t ht]
    calc
      _ = r * ∑ κ, continuedCoarsePartner n u t ψ κ *
          (continuedDiagonal n u t j ψ κ)⁻¹ * continuedCoarseGradient n u t ψ κ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro κ _
        ring
      _ = r^2*continuedGaugeFactor n u t j ψ := by
        rw [←continuedGaugeFactor_identity n u hunit hu j ψ ι (hz.trans precisionRadius_le_reference)]
        ring
  change (continuedDiagonal n u t j ψ μ * continuedDiagonal n u t j ψ ν *
    continuedGaugeFactor n u t j ψ)⁻¹ =
      (continuedParameter n u t j ψ μ)⁻¹ * (continuedParameter n u t j ψ ν)⁻¹ *
        (∑ κ, star (continuedCoarseGradient n u t ψ κ)*
          (continuedParameter n u t j ψ κ)⁻¹*continuedCoarseGradient n u t ψ κ)⁻¹
  rw [hs, hinv μ, hinv ν]
  simp only [mul_inv_rev, div_eq_mul_inv]
  field_simp [show r ≠ 0 from hr]

/-- Agreement with the actual real-momentum coefficient throughout each
local disc, including its removable physical zero mode. -/
theorem continuedCoefficient_actual (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ι μ ν : Fin 4) {z : ℂ}
    (hz : ‖z‖ ≤ precisionRadius) (hzreal : z.re = 0) :
    continuedCoefficient n u (coordinatePerturb ι z) j ψ μ ν =
      (coefficient n (perturbedRoots u (coordinatePerturb ι z)) j ψ μ ν : ℂ) := by
  let t := coordinatePerturb ι z
  have ht (κ : Fin 4) : (t κ).re = 0 := by
    unfold t coordinatePerturb
    split_ifs
    · exact hzreal
    · rfl
  have hvunit := perturbedRoots_unit u hunit t ht
  have hv := perturbedRoots_compatible u hu t
  by_cases hd : modeGradient (fun κ => (perturbedRoots u t 0 κ)^2) ψ = 0
  · rw [coefficient_one_of_gradient_zero n (perturbedRoots u t) hvunit hv j ψ hd,
      Complex.ofReal_one]
    apply continuedCoefficient_one_of_gradient_zero n u hunit hu j ψ ι μ ν hz
    funext κ
    rw [continuedCoarseGradient_actual]
    exact congrFun hd κ
  · rw [continuedCoefficient_eq_reciprocal n u hunit hu j ψ ι μ ν hz hzreal
        (continuedScaledLaplacian_ne_zero n u hunit hu t ht (j+1) ψ hd),
      coefficient_eq_reciprocal n (perturbedRoots u t) hvunit hv j ψ hd]
    have hg : continuedCoarseGradient n u t ψ =
        modeGradient (fun κ => (perturbedRoots u t 0 κ)^2) ψ := by
      funext κ
      exact continuedCoarseGradient_actual n u t ψ κ
    rw [hg]
    congr 2
    funext κ
    exact congrArg Inv.inv (continuedParameter_actual n u hunit hu t ht j ψ κ)

def momentumCoefficient (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  (coefficient 0 (momentumRoots p) j 1 μ ν : ℂ)

theorem momentumCoefficient_eq_of_phases (j : ℕ) (p q : Fin 4 → ℝ)
    (h : ∀ κ, Complex.exp ((p κ:ℂ)*Complex.I) = Complex.exp ((q κ:ℂ)*Complex.I))
    (μ ν : Fin 4) : momentumCoefficient j p μ ν = momentumCoefficient j q μ ν := by
  apply congrArg (fun x : ℝ => (x:ℂ))
  apply coefficient_eq_of_phase 0 0 j _ _ (momentumRoots_unit _) (momentumRoots_compatible _)
    (momentumRoots_unit _) (momentumRoots_compatible _)
  intro κ
  simpa only [momentumRoots_coarse, AddChar.one_apply, mul_one] using h κ

theorem momentumCoefficient_update (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) {s : ℝ}
    (hs : |s| ≤ precisionRadius) :
    momentumCoefficient j (Function.update p ι (p ι+s)) μ ν =
      continuedCoefficient 0 (momentumRoots p) (coordinatePerturb ι ((s:ℂ)*Complex.I)) j 1 μ ν := by
  let t := coordinatePerturb ι ((s:ℂ)*Complex.I)
  have ht : ∀ κ, (t κ).re = 0 := by intro κ; unfold t coordinatePerturb; split_ifs <;> simp
  rw [continuedCoefficient_actual 0 (momentumRoots p) (momentumRoots_unit p)
    (momentumRoots_compatible p) j 1 ι μ ν
    (by simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using hs)
    (by simp)]
  apply congrArg (fun x : ℝ => (x:ℂ))
  apply coefficient_eq_of_phase 0 0 j _ _ (momentumRoots_unit _) (momentumRoots_compatible _)
    (perturbedRoots_unit _ (momentumRoots_unit p) t ht)
    (perturbedRoots_compatible _ (momentumRoots_compatible p) t)
  intro κ
  simp only [AddChar.one_apply, mul_one, momentumRoots_coarse, momentumRoots_perturbed_coarse]
  by_cases h : κ = ι
  · subst κ
    simp only [Function.update_self, t, coordinatePerturb]
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [t, coordinatePerturb, h]

open Metric
open scoped Topology ContDiff

theorem momentumCoefficient_germs (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) (x : ℝ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 precisionRadius) ∧
      (∀ z : ℂ, ‖z‖ ≤ precisionRadius → ‖F z‖ ≤ 1107296256) ∧
      (∀ t : ℝ, |t| ≤ precisionRadius →
        momentumCoefficient j (Function.update p ι (x+t)) μ ν = F (t:ℂ)) := by
  let q := Function.update p ι x
  let F := fun z : ℂ => continuedCoefficient 0 (momentumRoots q)
    (coordinatePerturb ι (z*Complex.I)) j 1 μ ν
  refine ⟨F, ?_, ?_, ?_⟩
  · apply (differentiableOn_continuedCoefficient 0 (momentumRoots q) (momentumRoots_unit q)
      (momentumRoots_compatible q) j 1 ι μ ν).comp
        (differentiable_id.mul_const Complex.I).differentiableOn
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one, id_eq] using hz
  · intro z hz
    exact continuedCoefficient_norm_le 0 (momentumRoots q) (momentumRoots_unit q)
      (momentumRoots_compatible q) j 1 ι μ ν
      (by simpa only [norm_mul, Complex.norm_I, mul_one] using hz)
  · intro t ht
    simpa only [q, Function.update_self, Function.update_idem, F] using
      momentumCoefficient_update j q ι μ ν ht

theorem contDiff_momentumCoefficient_coordinate (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) :
    ContDiff ℝ ∞ (fun x : ℝ => momentumCoefficient j (Function.update p ι x) μ ν) := by
  apply HolomorphicDiskBounds.contDiff_of_germs _ precisionRadius_pos
  intro x
  obtain ⟨F, hF, _, hmatch⟩ := momentumCoefficient_germs j p ι μ ν x
  exact ⟨F, hF, hmatch⟩

theorem real_momentumCoefficient_iteratedDeriv_bound (j : ℕ) (p : Fin 4 → ℝ)
    (ι μ ν : Fin 4) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun y : ℝ => momentumCoefficient j (Function.update p ι y) μ ν) x‖ ≤
      (k.factorial : ℝ)*1107296256/(precisionRadius/2)^k :=
  HolomorphicDiskBounds.real_iteratedDeriv_bound _ precisionRadius_pos
    (momentumCoefficient_germs j p ι μ ν) k x

theorem momentumCoefficient_coordinate_periodic (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) :
    Function.Periodic (fun x : ℝ => momentumCoefficient j (Function.update p ι x) μ ν)
      (2*Real.pi) := by
  intro x
  apply momentumCoefficient_eq_of_phases
  intro κ
  by_cases h : κ = ι
  · subst κ
    simp only [Function.update_self]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · simp [h]

open Mettapedia.Analysis.FiniteFourierLocalization

theorem momentumCoefficient_multiCoefficient_decay (N j : ℕ) [NeZero N]
    (r : Fin 4 → ZMod N) (θ : Fin 4 → ℝ) (ι μ ν : Fin 4) :
    ‖multiCoefficient (2*Real.pi) N 3 r (fun p : Fin 4 → ℝ => momentumCoefficient j p μ ν) θ‖ ≤
      2*1107296256*Real.exp (-precisionDecayRate*((r ι).valMinAbs.natAbs:ℝ)) := by
  apply multiCoefficient_zmod_exp_decay N 3 r _ θ ι precisionRadius_pos
  · intro b
    simpa only [Fin.update_insertNth] using
      contDiff_momentumCoefficient_coordinate j (ι.insertNth 0 b) ι μ ν
  · intro b
    simpa only [Fin.update_insertNth] using
      momentumCoefficient_coordinate_periodic j (ι.insertNth 0 b) ι μ ν
  · intro b k x
    simpa only [Fin.update_insertNth] using
      real_momentumCoefficient_iteratedDeriv_bound j (ι.insertNth 0 b) ι μ ν k x

lemma coefficient_eq_momentumCoefficient (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (ψ : AddChar (Site 4 n) ℂ) (p : Fin 4 → ℝ)
    (hp : ∀ κ, (u 0 κ)^2*ψ (step κ) = Complex.exp ((p κ:ℂ)*Complex.I)) (μ ν : Fin 4) :
    (WilsonKineticCurvature.coefficient n u j ψ μ ν : ℂ) = momentumCoefficient j p μ ν := by
  apply congrArg (fun x : ℝ => (x:ℂ))
  apply coefficient_eq_of_phase n 0 j u (momentumRoots p) hunit hu
    (momentumRoots_unit p) (momentumRoots_compatible p)
  intro κ
  simpa only [momentumRoots_coarse, AddChar.one_apply, mul_one] using hp κ

theorem multiplier_coefficient_eq_multiCoefficient (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (θ : Fin 4 → ℝ) (hθ : ∀ μ, (u 0 μ)^2 = Complex.exp ((θ μ:ℂ)*Complex.I))
    (e f : Link 4 n) :
    multiplier n (fun ψ => Matrix.of (fun μ ν => (WilsonKineticCurvature.coefficient n u j ψ μ ν:ℂ))) e f =
      multiCoefficient (2*Real.pi) (n+3) 3 (fun ν => f.1 ν-e.1 ν)
        (fun p : Fin 4 → ℝ => momentumCoefficient j p e.2 f.2) θ := by
  have hc : Fintype.card (Site 4 n) = (n+3)^4 := by simp [Site]
  unfold multiplier multiCoefficient
  dsimp only [Matrix.of_apply]
  rw [hc, Nat.cast_pow]
  have hs := Equiv.sum_comp (momentumEquiv n)
    (fun χ : AddChar (Site 4 n) ℂ => χ e.1*star (χ f.1)*
      (WilsonKineticCurvature.coefficient n u j χ e.2 f.2:ℂ))
  rw [←hs]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply sum_congr rfl
  intro p _
  change momentumChar n p e.1*star (momentumChar n p f.1)*
    (WilsonKineticCurvature.coefficient n u j (momentumChar n p) e.2 f.2:ℂ) = _
  rw [momentumChar_pair]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply coefficient_eq_momentumCoefficient n j u hunit hu
  intro μ
  rw [hθ, momentumChar_step_exp, Circle.coe_exp, ←Complex.exp_add]
  refine congrArg Complex.exp ?_
  unfold mesh
  push_cast
  ring

private lemma link_dist_coordinate (n : ℕ) (e f : Link 4 n) :
    ∃ ν : Fin 4, dist e f = ((f.1 ν-e.1 ν).valMinAbs.natAbs:ℝ) := by
  obtain ⟨ν, _, hν⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty
    (fun ν => nndist (position e ν) (position f ν))
  refine ⟨ν, ?_⟩
  rw [dist_link_eq, dist_pi_def, hν]
  change dist (position e ν) (position f ν) = _
  rw [dist_comm, dist_eq_norm]
  change ‖coordinateCircle n (f.1 ν)-coordinateCircle n (e.1 ν)‖ = _
  rw [←map_sub, norm_coordinateCircle_eq]

/-- Spatial locality of the actual curvature coefficients, including near
and diagonal terms. The rate is fixed before volume and depth. -/
theorem multiplier_coefficient_entry_exp_decay (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (e f : Link 4 n) :
    ‖multiplier n (fun ψ => Matrix.of
        (fun μ ν => (WilsonKineticCurvature.coefficient n u j ψ μ ν:ℂ))) e f‖ ≤
      2*1107296256*Real.exp (-precisionDecayRate*dist e f) := by
  let θ := fun μ : Fin 4 => Complex.arg ((u 0 μ)^2)
  have hθ (μ : Fin 4) : (u 0 μ)^2 = Complex.exp ((θ μ:ℂ)*Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I ((u 0 μ)^2)
    rw [norm_pow, hunit, one_pow, Complex.ofReal_one, one_mul] at h
    exact h.symm
  obtain ⟨ν, hν⟩ := link_dist_coordinate n e f
  rw [multiplier_coefficient_eq_multiCoefficient n j u hunit hu θ hθ e f, hν]
  exact momentumCoefficient_multiCoefficient_decay (n+3) j (fun κ => f.1 κ-e.1 κ) θ ν e.2 f.2

theorem multiplier_coefficient_weighted_row_le (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖ = 1) (hu : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (e : Link 4 n) :
    (∑ f : Link 4 n, Real.exp ((precisionDecayRate/2)*dist e f)*
      ‖multiplier n (fun ψ => Matrix.of
        (fun μ ν => (WilsonKineticCurvature.coefficient n u j ψ μ ν:ℂ))) e f‖) ≤
      2*1107296256*exponentialVolumeBound 4 (precisionDecayRate/2) := by
  have hp (f : Link 4 n) : Real.exp ((precisionDecayRate/2)*dist e f)*
      ‖multiplier n (fun ψ => Matrix.of
        (fun μ ν => (WilsonKineticCurvature.coefficient n u j ψ μ ν:ℂ))) e f‖ ≤
      2*1107296256*Real.exp (-(precisionDecayRate/2)*dist e f) := by
    calc
      _ ≤ Real.exp ((precisionDecayRate/2)*dist e f)*
          (2*1107296256*Real.exp (-precisionDecayRate*dist e f)) :=
        mul_le_mul_of_nonneg_left (multiplier_coefficient_entry_exp_decay n j u hunit hu e f)
          (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ←Real.exp_add]; congr 2; ring
  calc
    _ ≤ ∑ f : Link 4 n, 2*1107296256*Real.exp (-(precisionDecayRate/2)*dist e f) :=
      sum_le_sum (fun f _ => hp f)
    _ = 2*1107296256*∑ f : Link 4 n, Real.exp (-(precisionDecayRate/2)*dist e f) := by rw [mul_sum]
    _ ≤ 2*1107296256*exponentialVolumeBound 4 (precisionDecayRate/2) :=
      mul_le_mul_of_nonneg_left (sum_exp_dist_le (by decide)
        (by have h := precisionDecayRate_pos; linarith) e) (by norm_num)

#print axioms coefficient_bounds
#print axioms clearedPrecision_eq_curvatureSymbol
#print axioms continuedCoefficient_iteratedDeriv_bound
#print axioms clearedPrecision_curvature_bounds
#print axioms multiplier_coefficient_weighted_row_le

end Mettapedia.QuantumTheory.YangMills.WilsonKineticCurvature
