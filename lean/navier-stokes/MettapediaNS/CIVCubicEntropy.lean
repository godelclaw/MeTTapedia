import MettapediaNS.CIVPartialDiffusion
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Cubic positive excess for partial diffusion

The cubic entropy of the positive excess has a continuously differentiable
multiplier. This permits classical spatial integration by parts even at
points where the excess first becomes positive. The drift contribution
retains its weak divergence; the lifted CIV drift need not be solenoidal.

The intended consumer is the weak comparison argument in
Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3. The cubic
entropy is an alternative to the squared entropy used there.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCubicEntropy

open Set Filter Function MeasureTheory
open CIVPartialDiffusion
open scoped Topology ContDiff

/-- The square of the positive part is differentiable even at zero. -/
theorem hasDerivAt_positive_square (z : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max z 0) z := by
  rcases lt_trichotomy z 0 with hn | rfl | hp
  · have he : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hn] with y hy
      simp [max_eq_right (le_of_lt (show y < 0 from hy))]
    simpa [max_eq_right (le_of_lt hn)] using
      (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq he
  · rw [hasDerivAt_iff_tendsto_slope]
    have he : slope (fun y : ℝ => (max y 0) ^ 2) 0 = fun y => max y 0 := by
      funext y
      rw [slope_def_field]
      by_cases hy : 0 < y
      · simp [max_eq_left (le_of_lt hy), pow_two, ne_of_gt hy]
      · simp [max_eq_right (le_of_not_gt hy)]
    rw [he]
    have hc : Continuous (fun y : ℝ => max y 0) := continuous_id.max continuous_const
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have he : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[𝓝 z] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hp] with y hy
      simp [max_eq_left (le_of_lt (show 0 < y from hy))]
    simpa [max_eq_left (le_of_lt hp)] using
      ((hasDerivAt_id z).pow 2).congr_of_eventuallyEq he

/-- The positive-square multiplier is globally C1; its derivative is
continuous at the activation threshold. -/
theorem contDiff_positive_square : ContDiff ℝ 1 (fun y : ℝ => (max y 0) ^ 2) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun y => (hasDerivAt_positive_square y).differentiableAt, ?_⟩
  have he : deriv (fun y : ℝ => (max y 0) ^ 2) = fun y => 2 * max y 0 :=
    funext fun y => (hasDerivAt_positive_square y).deriv
  rw [he]
  exact continuous_const.mul (continuous_id.max continuous_const)

private theorem positive_square_mul_self (z : ℝ) : (max z 0) ^ 2 * z = (max z 0) ^ 3 := by
  by_cases hz : 0 ≤ z
  · rw [max_eq_left hz]; ring
  · simp [max_eq_right (le_of_not_ge hz)]

/-- Cubic positive excess has a classical derivative at every point. -/
theorem hasDerivAt_positive_cube (z : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 3) (3 * (max z 0) ^ 2) z := by
  have h := (hasDerivAt_positive_square z).mul (hasDerivAt_id z)
  change HasDerivAt (fun y : ℝ => (max y 0) ^ 2 * y)
    (2 * max z 0 * z + (max z 0) ^ 2 * 1) z at h
  have he : (fun y : ℝ => (max y 0) ^ 2 * y) = fun y => (max y 0) ^ 3 :=
    funext positive_square_mul_self
  rw [he] at h
  convert h using 1
  by_cases hz : 0 ≤ z
  · rw [max_eq_left hz]; ring
  · simp [max_eq_right (le_of_not_ge hz)]

theorem contDiff_positive_cube : ContDiff ℝ 1 (fun y : ℝ => (max y 0) ^ 3) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun y => (hasDerivAt_positive_cube y).differentiableAt, ?_⟩
  have he : deriv (fun y : ℝ => (max y 0) ^ 3) = fun y => 3 * (max y 0) ^ 2 :=
    funext fun y => (hasDerivAt_positive_cube y).deriv
  rw [he]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual spatial derivative of the multiplier, including the zero
set of the excess. -/
theorem fderiv_positive_square {w : E → ℝ} {x : E}
    (hw : DifferentiableAt ℝ w x) (v : E) :
    fderiv ℝ (fun y => (max (w y) 0) ^ 2) x v =
      2 * max (w x) 0 * fderiv ℝ w x v := by
  have h := (hasDerivAt_positive_square (w x)).comp_hasFDerivAt x hw.hasFDerivAt
  simpa [Function.comp_def] using! congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

theorem fderiv_positive_cube {w : E → ℝ} {x : E}
    (hw : DifferentiableAt ℝ w x) (v : E) :
    fderiv ℝ (fun y => (max (w y) 0) ^ 3) x v =
      3 * (max (w x) 0) ^ 2 * fderiv ℝ w x v := by
  have h := (hasDerivAt_positive_cube (w x)).comp_hasFDerivAt x hw.hasFDerivAt
  simpa [Function.comp_def] using! congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- One genuine diffusive direction dissipates the cubic positive excess.
Only the positive excess, rather than the whole field, needs compact support. -/
theorem integral_positive_square_second_directional {w : E → ℝ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport (fun x => max (w x) 0)) (v : E) :
    (∫ x, (max (w x) 0) ^ 2 * directional v (directional v w) x ∂μ) =
      -2 * ∫ x, max (w x) 0 * (directional v w x) ^ 2 ∂μ := by
  let f : E → ℝ := fun x => (max (w x) 0) ^ 2
  let g : E → ℝ := directional v w
  have hfs : ContDiff ℝ 1 f := contDiff_positive_square.comp (hw.of_le (by simp))
  have hfc : HasCompactSupport f := hc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
  have hgs : ContDiff ℝ ∞ g := directional_smooth hw v
  have hfi : Integrable (fun x => fderiv ℝ f x v * g x) μ :=
    (((hfs.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hgs.continuous).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ v).mul_right
  have hgi : Integrable (fun x => f x * fderiv ℝ g x v) μ :=
    (hfs.continuous.mul
      ((hgs.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport
      hfc.mul_right
  have hfg : Integrable (fun x => f x * g x) μ :=
    (hfs.continuous.mul hgs.continuous).integrable_of_hasCompactSupport
      hfc.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hfi hgi hfg
    (fun _ _ => hfs.differentiable one_ne_zero |>.differentiableAt)
    (fun _ _ => hgs.differentiable (by simp) |>.differentiableAt)
  change (∫ x, f x * fderiv ℝ g x v ∂μ) = _
  rw [h]
  have he : (fun x => fderiv ℝ f x v * g x) =
      fun x => 2 * (max (w x) 0 * (directional v w x) ^ 2) := by
    funext x
    rw [show fderiv ℝ f x v = 2 * max (w x) 0 * fderiv ℝ w x v from
      fderiv_positive_square (hw.differentiable (by simp) |>.differentiableAt) v]
    dsimp [g, directional]
    ring
  rw [he, integral_const_mul]
  ring

/-- Partial diffusion retains the sum of the nonnegative directional
costs. No derivative in an undiffused direction is silently charged. -/
theorem integral_positive_square_partialLaplacian {n : ℕ} (V : Fin n → E)
    {w : E → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport (fun x => max (w x) 0)) :
    (∫ x, (max (w x) 0) ^ 2 * partialLaplacian V w x ∂μ) =
      -2 * ∫ x, ∑ j, max (w x) 0 * (directional (V j) w x) ^ 2 ∂μ := by
  have hsq : HasCompactSupport (fun x => (max (w x) 0) ^ 2) :=
    hc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
  have hi (j : Fin n) : Integrable (fun x => (max (w x) 0) ^ 2 *
      directional (V j) (directional (V j) w) x) μ :=
    (((hw.continuous.max continuous_const).pow 2).mul
      (directional_smooth (directional_smooth hw _) _).continuous).integrable_of_hasCompactSupport
      hsq.mul_right
  have hj (j : Fin n) : Integrable
      (fun x => max (w x) 0 * (directional (V j) w x) ^ 2) μ :=
    ((hw.continuous.max continuous_const).mul ((directional_smooth hw _).continuous.pow 2)).integrable_of_hasCompactSupport
      hc.mul_right
  simp only [partialLaplacian, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hi j), integral_finsetSum _ (fun j _ => hj j)]
  simp_rw [integral_positive_square_second_directional hw hc]
  rw [Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
/-- The cubic transport identity includes the weak drift divergence with
its exact sign. The divergence itself need only be locally integrable. -/
theorem integral_cubic_transport {w d : E → ℝ} {B : E → E}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport (fun x => max (w x) 0))
    (hB : Continuous B) (hd : LocallyIntegrable d μ)
    (hdiv : CIVTransportCommutator.HasWeakDivergence B d μ) :
    (∫ x, 3 * (max (w x) 0) ^ 2 * fderiv ℝ w x (B x) ∂μ) =
      -(∫ x, (max (w x) 0) ^ 3 * d x ∂μ) := by
  let e : E → ℝ := fun x => (max (w x) 0) ^ 3
  have hes : ContDiff ℝ 1 e := contDiff_positive_cube.comp hw
  have hec : HasCompactSupport e := hc.comp_left (g := fun z : ℝ => z ^ 3) (by norm_num)
  have hi : Integrable (fun x => fderiv ℝ e x (B x)) μ := by
    apply ((hes.continuous_fderiv one_ne_zero).clm_apply hB).integrable_of_hasCompactSupport
    apply (hec.fderiv ℝ).mono
    exact fun x => mt fun hx : fderiv ℝ e x = 0 => by simp [hx]
  have hj : Integrable (fun x => e x * d x) μ := by
    simpa only [smul_eq_mul] using
      hd.integrable_smul_left_of_hasCompactSupport hes.continuous hec
  have h := hdiv e hes hec
  rw [integral_add hi hj] at h
  have he : (fun x => fderiv ℝ e x (B x)) =
      fun x => 3 * (max (w x) 0) ^ 2 * fderiv ℝ w x (B x) :=
    funext fun x => fderiv_positive_cube (hw.differentiable one_ne_zero |>.differentiableAt) _
  rw [he] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The commutator price uses the supplied uniform scalar bound. It
requires no gradient norm and vanishes when the excess and error vanish. -/
theorem cubic_error_price {v U R : ℝ} (hv : 0 ≤ v) (hU : v ≤ U) :
    3 * R * v ^ 2 ≤ (3 / 2 : ℝ) * R ^ 2 + (3 * U / 2) * v ^ 3 := by
  have hpow : v ^ 4 ≤ U * v ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hU (pow_nonneg hv 3)
    nlinarith
  nlinarith [sq_nonneg (R - v ^ 2)]

end Mettapedia.FluidDynamics.NavierStokes.CIVCubicEntropy
