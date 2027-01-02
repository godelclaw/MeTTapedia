import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStationaryForce
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedInputFisher

/-!
# Centered connector variance for the normalized averaged kernel

The squared direction of the centered connector carries the variance of
the sixteen unit-quaternion paths. This improves the product input Fisher
bound by one factor of the local mean defect. The reverse conditional
variance is averaged under the actual generated retained law.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

noncomputable section

open Finset MeasureTheory
open scoped Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConnectorVariance

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedBlock SU2WilsonAveragedStationaryForce
open MaxwellAveragedBlock (Cell)
open WilsonBlockElimination WilsonGeneratedInputFisher CompactTransferGap

/-- The exact path variance has a radial expression. -/
theorem path_spread_eq {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    (∑ ε : Cell 4, ‖quaternion (path U l ε) - mean U l‖ ^ 2) =
      16 * (1 - ‖mean U l‖ ^ 2) := by
  let m := mean U l
  have hcard : Fintype.card (Cell 4) = 16 := by norm_num [Cell]
  have hsum : (∑ ε : Cell 4, quaternion (path U l ε)) = (16 : ℝ) • m := by
    change _ = (16 : ℝ) • ((1/16 : ℝ) • _)
    rw [smul_smul]
    norm_num
  have hi : (∑ ε : Cell 4, ⟪quaternion (path U l ε), m⟫_ℝ) = 16 * ‖m‖ ^ 2 := by
    rw [← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  change (∑ ε : Cell 4, ‖quaternion (path U l ε) - m‖ ^ 2) = _
  simp_rw [norm_sub_sq_real, norm_quaternion, one_pow]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hi]
  simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  ring

def connectorDirection {n : ℕ} (U : Field (doubleIndex n)) (Y : Site 4 n → Cell 4 → ℍ)
    (l : Link 4 n) : ℍ :=
  (1/16 : ℝ) • ∑ ε, endpointVariation (quaternion (path U l ε) - mean U l)
    (Y l.1 ε) (Y (l.1 + step l.2) ε)

def connectorBudget {n : ℕ} (Y : Site 4 n → Cell 4 → ℍ) (l : Link 4 n) : ℝ :=
  (1/16 : ℝ) * ∑ ε, (‖Y l.1 ε‖ + ‖Y (l.1 + step l.2) ε‖) ^ 2

def connectorDirections (n : ℕ) (Y : Site 4 n → Cell 4 → ℍ) :
    C(Field (doubleIndex n), Link 4 n → ℍ) :=
  ⟨fun U => connectorDirection U Y, by
    apply continuous_pi
    intro l
    have hs : Continuous (fun U : Field (doubleIndex n) =>
        ∑ ε, endpointVariation (quaternion (path U l ε) - mean U l)
          (Y l.1 ε) (Y (l.1 + step l.2) ε)) := by
      apply continuous_finsetSum
      intro ε _
      have hp := (continuous_quaternion.comp (continuous_path l ε)).sub (continuous_mean l)
      have h := (hp.const_mul (Y l.1 ε)).sub (hp.mul_const (Y (l.1 + step l.2) ε))
      exact h
    have h := hs.const_smul (1/16 : ℝ)
    exact h⟩

/-- The connector direction contains one full factor of the path dispersion. -/
theorem connector_direction_sq_le {n : ℕ} (U : Field (doubleIndex n))
    (Y : Site 4 n → Cell 4 → ℍ) (l : Link 4 n) :
    ‖connectorDirection U Y l‖ ^ 2 ≤ connectorBudget Y l * (1 - ‖mean U l‖ ^ 2) := by
  let a (ε : Cell 4) := ‖Y l.1 ε‖ + ‖Y (l.1 + step l.2) ε‖
  let p (ε : Cell 4) := quaternion (path U l ε) - mean U l
  have hn : ‖∑ ε, endpointVariation (p ε) (Y l.1 ε) (Y (l.1 + step l.2) ε)‖ ≤
      ∑ ε, a ε * ‖p ε‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ε _ => ?_)
    unfold endpointVariation
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul]; dsimp only [a]; ring)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg _) hn)).mpr hn
  have hc := sum_mul_sq_le_sq_mul_sq univ a (fun ε => ‖p ε‖)
  change ‖(1/16 : ℝ) • ∑ ε, endpointVariation (p ε) (Y l.1 ε)
    (Y (l.1 + step l.2) ε)‖ ^ 2 ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/16), mul_pow]
  change _ ≤ ((1/16 : ℝ) * ∑ ε, a ε ^ 2) * _
  rw [show (∑ ε, ‖p ε‖ ^ 2) = 16 * (1 - ‖mean U l‖ ^ 2) from path_spread_eq U l] at hc
  nlinarith only [hsq, hc]

/-- The bad annulus is paid by the same mean defect as the centered
direction, including at zero mean. -/
theorem row_fisher_le_of_spread {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (q d : ℍ) (hq : ‖q‖ ≤ 1) (hd : ‖d‖ ^ 2 ≤ b * (1 - ‖q‖ ^ 2)) :
    rowFisher s q d ≤
      b * ((2*s+416) * (1-‖q‖^2) + 3*s^2*(1-‖q‖^2)^2) := by
  let w := 1 - ‖q‖ ^ 2
  have hw : 0 ≤ w := by dsimp only [w]; nlinarith [norm_nonneg q]
  change ‖d‖ ^ 2 ≤ b * w at hd
  change _ ≤ b * ((2*s+416)*w+3*s^2*w^2)
  by_cases hr : (1/2 : ℝ) ≤ ‖q‖
  · have h := (rowFisher_regular hs q d hr).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
    nlinarith only [h, mul_nonneg hb (show 0 ≤ 3*s^2*w^2 by positivity)]
  · have hw' : (3/4 : ℝ) ≤ w := by
      dsimp only [w]
      nlinarith [norm_nonneg q, lt_of_not_ge hr]
    have h := (rowFisher_global s q d).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
    have he := mul_le_mul_of_nonneg_left (show 2 ≤ 3*w by linarith) (by
      positivity : 0 ≤ b*s^2*w)
    nlinarith only [h, he, show 0 ≤ b * ((2*s+416)*w) by positivity]

/-- The sign agrees with the logarithmic input density. It has the same
variance as the corresponding centered negative-log connector score. -/
def inputScoreMark (n : ℕ) (s : ℝ) (D : C(Field (doubleIndex n), Link 4 n → ℍ)) :
    C(Field n × Field (doubleIndex n), ℝ) :=
  ⟨fun x => sumInputScore s (mean x.2) (D x.2) x.1, by
    unfold sumInputScore
    apply continuous_finsetSum
    intro l _
    have hq : Continuous (fun x : Field n × Field (doubleIndex n) => mean x.2 l) :=
      (continuous_mean l).comp continuous_snd
    have hd : Continuous (fun x : Field n × Field (doubleIndex n) => D x.2 l) :=
      (continuous_apply l).comp (D.continuous.comp continuous_snd)
    have hv : Continuous (fun x : Field n × Field (doubleIndex n) => x.1 l) :=
      (continuous_apply l).comp continuous_fst
    have h := (continuous_centerScore_all s).comp ((hq.prodMk hd).prodMk hv)
    exact h⟩

/-- The original retained marginal measure is used to average its full
reverse conditional variance. The fine prior can be any positive law
with the indicated first and second mean-defect moments. -/
theorem averaged_reverse_variance_le (n : ℕ) {β s A B : ℝ} (hβ : 1 ≤ β)
    (hs : 0 ≤ s) (hsβ : s ≤ 8*β)
    (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (D : C(Field (doubleIndex n), Link 4 n → ℍ)) (b : Link 4 n → ℝ)
    (hb : ∀ l, 0 ≤ b l)
    (hD : ∀ U l, ‖D U l‖ ^ 2 ≤ b l * (1 - ‖mean U l‖ ^ 2))
    (hA : ∀ l : Link 4 n, (∫ U, β * (1 - ‖mean U l‖) ∂fineLaw n W) ≤ A)
    (hB : ∀ l : Link 4 n, (∫ U, (β * (1 - ‖mean U l‖)) ^ 2 ∂fineLaw n W) ≤ B) :
    let WJ := WilsonKernelTransport.joint volume (kernel n s) W
    let F := inputScoreMark n s D
    expectation volume (coarseDensity n s W)
      (fiberCovariance volume WJ (WilsonKernelTransport.joint_pos volume (kernel n s) W hW) F F)
      ≤ (864*A+768*B) * ∑ l, b l := by
  let WJ := WilsonKernelTransport.joint volume (kernel n s) W
  let F := inputScoreMark n s D
  have hWJ : ∀ p, 0 < WJ p := WilsonKernelTransport.joint_pos volume (kernel n s) W hW
  change expectation volume (coarseDensity n s W) (fiberCovariance volume WJ hWJ F F) ≤ _
  have ht := covariance_decomposition (volume : Measure (Field n))
    (volume : Measure (Field (doubleIndex n))) WJ hWJ F F
  change _ = covariance volume (coarseDensity n s W) _ _ +
    expectation volume (coarseDensity n s W) (fiberCovariance volume WJ hWJ F F) at ht
  have hc := covariance_self_nonneg volume (coarseDensity n s W)
    (WilsonBlockElimination.project volume WJ hWJ F) (coarseDensity_pos n s W hW)
  have h1 : expectation volume (coarseDensity n s W) (fiberCovariance volume WJ hWJ F F) ≤
      expectation (volume.prod volume) WJ (F ^ 2) := by
    calc
      _ ≤ covariance (volume.prod volume) WJ F F := by linarith only [ht, hc]
      _ ≤ _ := by
        rw [covariance, pow_two]
        linarith only [sq_nonneg (expectation (volume.prod volume) WJ F)]
  have h2 : expectation (volume.prod volume) WJ (F ^ 2) =
      ∫ U, ∑ l : Link 4 n, rowFisher s (mean U l) (D U l) ∂fineLaw n W := by
    rw [← integral_normalizedLaw _ _ hWJ]
    simpa only [F, WJ, inputScoreMark, ContinuousMap.coe_mk, ContinuousMap.pow_apply,
      ContinuousMap.one_apply, one_mul, jointLaw] using
      joint_input_fisher_identity n s W hW 1 D
  apply h1.trans
  rw [h2]
  let μ := fineLaw n W
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _ hW
  have hi (l : Link 4 n) : Integrable (fun U => rowFisher s (mean U l) (D U l)) μ :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  rw [integral_finsetSum _ (fun l _ => hi l)]
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  let z (U : Field (doubleIndex n)) := β * (1 - ‖mean U l‖)
  have hz : Continuous z := by dsimp only [z]; fun_prop
  have hp (U : Field (doubleIndex n)) :
      rowFisher s (mean U l) (D U l) ≤ b l * (864*z U+768*(z U)^2) := by
    let w := 1 - ‖mean U l‖^2
    have hq := norm_mean_le U l
    have hw : 0 ≤ w := by dsimp only [w]; nlinarith [norm_nonneg (mean U l)]
    have hwz : β*w ≤ 2*z U := by
      have h : w ≤ 2 * (1 - ‖mean U l‖) := by dsimp only [w]; nlinarith
      simpa only [z, mul_left_comm] using mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ β)
    have hsw : s*w ≤ 16*z U := by
      have h := mul_le_mul_of_nonneg_right hsβ hw
      nlinarith only [h, hwz]
    have hsq := (sq_le_sq₀ (mul_nonneg hs hw) (le_trans (mul_nonneg hs hw) hsw)).mpr hsw
    have hlin : (2*s+416)*w ≤ 864*z U := by
      have h := mul_le_mul_of_nonneg_right (by linarith : 2*s+416 ≤ 432*β) hw
      nlinarith only [h, hwz]
    have hh : ((2*s+416)*w + 3*s^2*w^2) ≤ 864*z U+768*(z U)^2 := by
      nlinarith only [hlin, hsq]
    exact (row_fisher_le_of_spread hs (hb l) _ _ hq (hD U l)).trans
      (mul_le_mul_of_nonneg_left hh (hb l))
  apply (integral_mono (hi l)
    (IntegralKernel.integrable_continuous_fun μ (by fun_prop)) hp).trans
  have hLI : Integrable (fun U => 864 * z U) μ :=
    IntegralKernel.integrable_continuous_fun μ (continuous_const.mul hz)
  have hRI : Integrable (fun U => 768 * (z U)^2) μ :=
    IntegralKernel.integrable_continuous_fun μ (continuous_const.mul (hz.pow 2))
  rw [integral_const_mul (b l), integral_add hLI hRI,
    integral_const_mul (864 : ℝ), integral_const_mul (768 : ℝ)]
  have hL := mul_le_mul_of_nonneg_left (hA l) (show 0 ≤ (864 : ℝ) by norm_num)
  have hR := mul_le_mul_of_nonneg_left (hB l) (show 0 ≤ (768 : ℝ) by norm_num)
  change 864 * (∫ U, z U ∂μ) ≤ 864 * A at hL
  change 768 * (∫ U, (z U)^2 ∂μ) ≤ 768 * B at hR
  calc
    _ ≤ b l * (864 * A + 768 * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hL hR) (hb l)
    _ = _ := mul_comm _ _

open SU2WilsonAveragedFiniteEnergy in
theorem original_wilson_averaged_reverse_variance_le (n : ℕ) {β : ℝ} (hβ : 1 ≤ β)
    (D : C(Field (doubleIndex n), Link 4 n → ℍ)) (b : Link 4 n → ℝ)
    (hb : ∀ l, 0 ≤ b l)
    (hD : ∀ U l, ‖D U l‖ ^ 2 ≤ b l * (1 - ‖mean U l‖ ^ 2)) :
    let W := SU2WilsonAveragedBlock.wilsonDensity n β
    let WJ := WilsonKernelTransport.joint volume (kernel n (4*β)) W
    let F := inputScoreMark n (4*β) D
    expectation volume (coarseDensity n (4*β) W)
      (fiberCovariance volume WJ
        (WilsonKernelTransport.joint_pos volume (kernel n (4*β)) W
          (SU2WilsonAveragedBlock.wilsonDensity_pos n β)) F F)
      ≤ (864 * coherenceMomentBudget 1 + 768 * coherenceMomentBudget 2) * ∑ l, b l := by
  apply averaged_reverse_variance_le n hβ (by linarith) (by linarith) _
    (SU2WilsonAveragedBlock.wilsonDensity_pos n β) D b hb hD
  · intro l
    simpa only [pow_one] using wilson_mean_coherence_moment_le n (by linarith) l 1
  · intro l
    exact wilson_mean_coherence_moment_le n (by linarith) l 2

open SU2WilsonAveragedFiniteEnergy in
theorem original_wilson_connector_variance_le (n : ℕ) {β : ℝ} (hβ : 1 ≤ β)
    (Y : Site 4 n → Cell 4 → ℍ) :
    let W := SU2WilsonAveragedBlock.wilsonDensity n β
    let WJ := WilsonKernelTransport.joint volume (kernel n (4*β)) W
    let F := inputScoreMark n (4*β) (connectorDirections n Y)
    expectation volume (coarseDensity n (4*β) W)
      (fiberCovariance volume WJ
        (WilsonKernelTransport.joint_pos volume (kernel n (4*β)) W
          (SU2WilsonAveragedBlock.wilsonDensity_pos n β)) F F)
      ≤ (864 * coherenceMomentBudget 1 + 768 * coherenceMomentBudget 2) *
        ∑ l, connectorBudget Y l := by
  apply original_wilson_averaged_reverse_variance_le n hβ
    (connectorDirections n Y) (connectorBudget Y)
  · intro l
    unfold connectorBudget
    positivity
  · exact fun U l => connector_direction_sq_le U Y l

def firstGeneratedMomentBudget (k : ℕ) : ℝ :=
  256^k * (((512 * WilsonGeneratedSourceEntry.entropy)^k+2^k*(k.factorial : ℝ)) /
    WilsonGeneratedNormalizerMoments.curvatureRate^k)

open SU2WilsonAveragedFiniteEnergy SU2WilsonAveragedNormalizer
open SU2WilsonAveragedNormalizerExtraction WilsonGeneratedNormalizerMoments

theorem first_generated_mean_coherence_moment_le (n : ℕ) {β w : ℝ}
    (hβ : 0 < β) (hw : 4*β ≤ w) (l : Link 4 n) (k : ℕ) :
    (∫ U, (β*(1-‖mean U l‖))^k ∂fineLaw n (WilsonGeneratedSourceEntry.density n β w)) ≤
      firstGeneratedMomentBudget k := by
  let μ := fineLaw n (WilsonGeneratedSourceEntry.density n β w)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β w)
  have hN := source_neighborhood_power k n 0 hβ hw l ∅
  simp only [WilsonKineticReference.energy, sum_empty, mul_zero, Real.exp_zero, one_mul,
    card_empty, Nat.cast_zero, mul_one] at hN
  have hpoint (U : Field (doubleIndex n)) :
      (β*(1-‖mean U l‖))^k ≤ ((β*256)*neighborhoodAction U l)^k := by
    have h := (norm_defect_le_meanDefect U l).trans (meanDefect_local_curvature_le U l)
    change 1-‖mean U l‖ ≤ 256 * neighborhoodAction U l at h
    apply pow_le_pow_left₀ (mul_nonneg hβ.le (sub_nonneg.mpr (norm_mean_le U l))) _ k
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hβ.le
  have hcont : Continuous (fun U : Field (doubleIndex n) => neighborhoodAction U l) := by
    unfold neighborhoodAction SU2WilsonBlockIntegration.potential holonomy
    fun_prop
  calc
    _ ≤ ∫ U, ((β*256)*neighborhoodAction U l)^k ∂μ :=
      integral_mono (IntegralKernel.integrable_continuous_fun μ (by fun_prop))
        (IntegralKernel.integrable_continuous_fun μ ((continuous_const.mul hcont).pow k)) hpoint
    _ = (β*256)^k * (∫ U, (neighborhoodAction U l)^k ∂μ) := by
      rw [← integral_const_mul ((β*256)^k)]
      exact integral_congr_ae (ae_of_all μ fun U => mul_pow _ _ _)
    _ ≤ (β*256)^k *
        (((512 * WilsonGeneratedSourceEntry.entropy)^k+2^k*(k.factorial : ℝ)) /
          (curvatureRate*β)^k) := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by
      unfold firstGeneratedMomentBudget
      rw [mul_pow β, mul_pow curvatureRate]
      field_simp [pow_ne_zero k hβ.ne', pow_ne_zero k curvatureRate_pos.ne']

/-- The same averaged connector bound also holds for the next step after
one actual normalized Wilson integration. -/
theorem first_generated_averaged_reverse_variance_le (n : ℕ) {β w s : ℝ} (hβ : 1 ≤ β)
    (hw : 4*β ≤ w) (hs : 0 ≤ s) (hsβ : s ≤ 8*β)
    (D : C(Field (doubleIndex n), Link 4 n → ℍ)) (b : Link 4 n → ℝ)
    (hb : ∀ l, 0 ≤ b l)
    (hD : ∀ U l, ‖D U l‖ ^ 2 ≤ b l * (1 - ‖mean U l‖ ^ 2)) :
    let W := WilsonGeneratedSourceEntry.density n β w
    let WJ := WilsonKernelTransport.joint volume (kernel n s) W
    let F := inputScoreMark n s D
    expectation volume (coarseDensity n s W)
      (fiberCovariance volume WJ
        (WilsonKernelTransport.joint_pos volume (kernel n s) W
          (WilsonGeneratedSourceEntry.density_pos n β w)) F F)
      ≤ (864 * firstGeneratedMomentBudget 1 + 768 * firstGeneratedMomentBudget 2) *
        ∑ l, b l := by
  apply averaged_reverse_variance_le n hβ hs hsβ _ (WilsonGeneratedSourceEntry.density_pos n β w)
    D b hb hD
  · intro l
    simpa only [pow_one] using first_generated_mean_coherence_moment_le n (by linarith) hw l 1
  · intro l
    exact first_generated_mean_coherence_moment_le n (by linarith) hw l 2

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConnectorVariance
