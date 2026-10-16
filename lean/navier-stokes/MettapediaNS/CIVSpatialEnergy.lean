import MettapediaNS.CIVCubicEntropy

/-!
# Spatial energy estimate for the CIV comparison

The actual partially diffusive transport operator is tested against the
cubic positive excess. All integrations are performed on the spatial
field; the weak divergence of the drift is retained. The smoothing error
is charged only on a measurable set containing the positive excess.

This is the spatial step in the comparison argument of
Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3. A time
integration and the mollifier limit are separate steps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSpatialEnergy

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVPartialDiffusion CIVCubicEntropy
open scoped Topology ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
private theorem integrable_weighted {w r : E → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport (fun x => max (w x) 0))
    (hr : LocallyIntegrable r μ) :
    Integrable (fun x => 3 * (max (w x) 0) ^ 2 * r x) μ := by
  have hs : HasCompactSupport (fun x => 3 * (max (w x) 0) ^ 2) :=
    hc.comp_left (g := fun z : ℝ => 3 * z ^ 2) (by norm_num)
  have hcont : Continuous (fun x => 3 * (max (w x) 0) ^ 2) :=
    continuous_const.mul ((hw.max continuous_const).pow 2)
  simpa only [smul_eq_mul] using
    hr.integrable_smul_left_of_hasCompactSupport hcont hs

/-- Exact balance for the partially diffusive transport operator.
The drift may have nonzero weak divergence. -/
theorem cubic_spatial_balance {n : ℕ} (V : Fin n → E)
    {w d : E → ℝ} {B : E → E}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport (fun x => max (w x) 0))
    (hB : Continuous B) (hd : LocallyIntegrable d μ)
    (hdiv : CIVTransportCommutator.HasWeakDivergence B d μ) :
    (∫ x, 3 * (max (w x) 0) ^ 2 *
      (partialLaplacian V w x - fderiv ℝ w x (B x)) ∂μ) +
        6 * (∫ x, ∑ j, max (w x) 0 * (directional (V j) w x) ^ 2 ∂μ) =
      ∫ x, (max (w x) 0) ^ 3 * d x ∂μ := by
  have hL := integrable_weighted (μ := μ) hw.continuous hc
    (partialLaplacian_smooth hw V).continuous.locallyIntegrable
  have hT := integrable_weighted (μ := μ) hw.continuous hc
    (((hw.fderiv_right (m := ∞) (by simp)).continuous.clm_apply hB).locallyIntegrable)
  have hdiff := integral_positive_square_partialLaplacian (μ := μ) V hw hc
  have hdrift := integral_cubic_transport (μ := μ) (hw.of_le (by simp)) hc hB hd hdiv
  simp_rw [mul_sub]
  rw [integral_sub hL hT]
  have he : (fun x => 3 * (max (w x) 0) ^ 2 * partialLaplacian V w x) =
      fun x => 3 * ((max (w x) 0) ^ 2 * partialLaplacian V w x) := by
    funext x; ring
  rw [he, integral_const_mul, hdiff, hdrift]
  ring

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- The integrated error price only uses the mean-square error on a set
containing the excess. No global square-integrability is required. -/
theorem integrated_error_price_local {w R : E → ℝ} {U : ℝ} {K : Set E}
    (hw : Continuous w) (hc : HasCompactSupport (fun x => max (w x) 0))
    (hR : LocallyIntegrable R μ) (hK : MeasurableSet K)
    (hs : support (fun x => max (w x) 0) ⊆ K)
    (hR2 : IntegrableOn (fun x => (R x) ^ 2) K μ)
    (hU : ∀ x, max (w x) 0 ≤ U) :
    (∫ x, 3 * (max (w x) 0) ^ 2 * R x ∂μ) ≤
      (3 / 2 : ℝ) * (∫ x in K, (R x) ^ 2 ∂μ) +
        (3 * U / 2) * (∫ x, (max (w x) 0) ^ 3 ∂μ) := by
  have hec : HasCompactSupport (fun x => (max (w x) 0) ^ 3) :=
    hc.comp_left (g := fun z : ℝ => z ^ 3) (by norm_num)
  have hei : Integrable (fun x => (max (w x) 0) ^ 3) μ :=
    ((hw.max continuous_const).pow 3).integrable_of_hasCompactSupport hec
  have hiR : Integrable (K.indicator (fun x => (R x) ^ 2)) μ :=
    (integrable_indicator_iff hK).mpr hR2
  have hh := integral_mono (integrable_weighted hw hc hR)
    ((hiR.const_mul (3 / 2 : ℝ)).add (hei.const_mul (3 * U / 2))) (fun x => ?_)
  · simp only [Pi.add_apply] at hh
    rw [integral_add (hiR.const_mul (3 / 2 : ℝ)) (hei.const_mul (3 * U / 2))] at hh
    simpa only [integral_const_mul, integral_indicator hK] using hh
  · by_cases hx : x ∈ K
    · simpa only [Pi.add_apply, indicator_of_mem hx] using
        (show 3 * (max (w x) 0) ^ 2 * R x ≤
            (3 / 2 : ℝ) * (R x) ^ 2 + (3 * U / 2) * (max (w x) 0) ^ 3 by
          nlinarith [cubic_error_price (le_max_right (w x) 0) (hU x) (R := R x)])
    · have hz : max (w x) 0 = 0 := by
        by_contra hn
        exact hx (hs hn)
      simp [hz, indicator_of_notMem hx]

/-- The full spatial inequality retains diffusion, drift divergence, the
local mean-square error, and a nonnegative supersolution defect. -/
theorem cubic_spatial_energy_le {n : ℕ} (V : Fin n → E)
    {w d R a : E → ℝ} {B : E → E} {D U : ℝ} {K : Set E}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport (fun x => max (w x) 0))
    (hB : Continuous B) (hd : LocallyIntegrable d μ)
    (hdiv : CIVTransportCommutator.HasWeakDivergence B d μ)
    (hdb : ∀ x, d x ≤ D) (hR : LocallyIntegrable R μ)
    (ha : LocallyIntegrable a μ) (han : ∀ x, 0 ≤ a x)
    (hK : MeasurableSet K) (hs : support (fun x => max (w x) 0) ⊆ K)
    (hR2 : IntegrableOn (fun x => (R x) ^ 2) K μ)
    (hU : ∀ x, max (w x) 0 ≤ U) :
    (∫ x, 3 * (max (w x) 0) ^ 2 *
      (partialLaplacian V w x - fderiv ℝ w x (B x) + R x - a x) ∂μ) +
        6 * (∫ x, ∑ j, max (w x) 0 * (directional (V j) w x) ^ 2 ∂μ) ≤
      (D + 3 * U / 2) * (∫ x, (max (w x) 0) ^ 3 ∂μ) +
        (3 / 2 : ℝ) * (∫ x in K, (R x) ^ 2 ∂μ) := by
  have hbase := integrable_weighted (μ := μ) hw.continuous hc
    (((partialLaplacian_smooth hw V).continuous.sub
      ((hw.fderiv_right (m := ∞) (by simp)).continuous.clm_apply hB)).locallyIntegrable)
  simp only [Pi.sub_apply] at hbase
  have hRi := integrable_weighted hw.continuous hc hR
  have hai := integrable_weighted hw.continuous hc ha
  have hec : HasCompactSupport (fun x => (max (w x) 0) ^ 3) :=
    hc.comp_left (g := fun z : ℝ => z ^ 3) (by norm_num)
  have hecont : Continuous (fun x => (max (w x) 0) ^ 3) :=
    (hw.continuous.max continuous_const).pow 3
  have hei : Integrable (fun x => (max (w x) 0) ^ 3) μ :=
    hecont.integrable_of_hasCompactSupport hec
  have hdi : Integrable (fun x => (max (w x) 0) ^ 3 * d x) μ := by
    simpa only [smul_eq_mul] using
      hd.integrable_smul_left_of_hasCompactSupport hecont hec
  have hdprice : (∫ x, (max (w x) 0) ^ 3 * d x ∂μ) ≤
      D * (∫ x, (max (w x) 0) ^ 3 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono hdi (hei.const_mul D)
    intro x
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hdb x) (pow_nonneg (le_max_right (w x) 0) 3)
  have haprice : 0 ≤ (∫ x, 3 * (max (w x) 0) ^ 2 * a x ∂μ) :=
    integral_nonneg fun x => mul_nonneg (by positivity) (han x)
  have hbalance := cubic_spatial_balance V hw hc hB hd hdiv
  have hprice := integrated_error_price_local hw.continuous hc hR hK hs hR2 hU
  have he : (fun x => 3 * (max (w x) 0) ^ 2 *
      (partialLaplacian V w x - fderiv ℝ w x (B x) + R x - a x)) =
      fun x => (3 * (max (w x) 0) ^ 2 *
        (partialLaplacian V w x - fderiv ℝ w x (B x)) +
          3 * (max (w x) 0) ^ 2 * R x) - 3 * (max (w x) 0) ^ 2 * a x := by
    funext x; ring
  have hsum : Integrable (fun x =>
      3 * (max (w x) 0) ^ 2 * (partialLaplacian V w x - fderiv ℝ w x (B x)) +
        3 * (max (w x) 0) ^ 2 * R x) μ := hbase.add hRi
  rw [he, integral_sub hsum hai, integral_add hbase hRi]
  nlinarith

end Mettapedia.FluidDynamics.NavierStokes.CIVSpatialEnergy
