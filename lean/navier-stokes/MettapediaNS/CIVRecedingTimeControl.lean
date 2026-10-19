import MettapediaNS.CIVRecedingActual
import MettapediaNS.CIVLiftedTimeControl

/-!
# Time derivatives of actual meridional density observations

The density equation is integrated in ordinary meridional spatial
measure. Every flux derivative is moved to the compact test before it
is estimated. Qualitative smoothness justifies differentiation under
the integral; no uniform scalar time derivative is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingTimeControl

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion
open CIVRecedingEquation CIVRecedingActual CIVLiftedTimeControl
open scoped Topology ContDiff

private abbrev er : Plane := (1, 0)
private abbrev ez : Plane := (0, 1)
private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

private theorem spatial_directional {f : Profile} (hf : ContDiff ℝ ∞ f)
    (e : Plane) (t : ℝ) :
    directional e (fun x : Plane => f (t, x)) = fun x => directional (0, e) f (t, x) := by
  funext x
  have hd := (hf.differentiable (by simp) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  simpa only [directional, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : Plane →L[ℝ] ℝ => L e) hd.fderiv

private theorem spatial_second {f : Profile} (hf : ContDiff ℝ ∞ f) (e : Plane) (t : ℝ) :
    directional e (directional e (fun x : Plane => f (t, x))) =
      fun x => directional (0, e) (directional (0, e) f) (t, x) := by
  rw [spatial_directional hf, spatial_directional (directional_smooth hf _)]

def spatialPairing (δ : ℝ) (Θ JR JZ : Profile) (ψ : Plane → ℝ) (t : ℝ) : Plane → ℝ := fun x =>
  Θ (t, x) * (directional er (directional er ψ) x +
    δ ^ 2 * directional ez (directional ez ψ) x) +
    JR (t, x) * directional er ψ x + JZ (t, x) * directional ez ψ x

private theorem paired_integrable {f ψ : Plane → ℝ} (hf : Continuous f)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : Integrable (fun x => f x * ψ x) :=
  (hf.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left

theorem spatialPairing_integrable {Θ JR JZ : Profile} (hΘ : ContDiff ℝ ∞ Θ)
    (hJR : ContDiff ℝ ∞ JR) (hJZ : ContDiff ℝ ∞ JZ) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (δ t : ℝ) :
    Integrable (spatialPairing δ Θ JR JZ ψ t) := by
  have hq : Continuous (fun x : Plane => Θ (t, x)) :=
    (hΘ.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hr : Continuous (fun x : Plane => JR (t, x)) :=
    (hJR.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hz : Continuous (fun x : Plane => JZ (t, x)) :=
    (hJZ.comp (contDiff_const.prodMk contDiff_id)).continuous
  have iRR := paired_integrable hq (directional_smooth (directional_smooth hψ er) er)
    (directional_compact (directional_compact hc er) er)
  have iZZ := paired_integrable hq (directional_smooth (directional_smooth hψ ez) ez)
    (directional_compact (directional_compact hc ez) ez)
  have iR := paired_integrable hr (directional_smooth hψ er) (directional_compact hc er)
  have iZ := paired_integrable hz (directional_smooth hψ ez) (directional_compact hc ez)
  have he : spatialPairing δ Θ JR JZ ψ t = fun x =>
      ((Θ (t, x) * directional er (directional er ψ) x +
        δ ^ 2 * (Θ (t, x) * directional ez (directional ez ψ) x)) +
        JR (t, x) * directional er ψ x) + JZ (t, x) * directional ez ψ x := by
    funext x
    unfold spatialPairing
    ring
  rw [he]
  exact ((iRR.add (iZZ.const_mul (δ ^ 2))).add iR).add iZ

/-- The compact observation uses only the density PDE on the spatial
test support at this time. No equation is imposed on cutoff regions. -/
theorem hasDerivAt_density_observation {Θ JR JZ : Profile}
    (hΘ : ContDiff ℝ ∞ Θ) (hJR : ContDiff ℝ ∞ JR) (hJZ : ContDiff ℝ ∞ JZ)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (δ t : ℝ)
    (heq : ∀ x ∈ tsupport ψ, densityResidual δ Θ JR JZ (t, x) = 0) :
    HasDerivAt (fun a => ∫ x, ψ x * Θ (a, x))
      (∫ x, spatialPairing δ Θ JR JZ ψ t x) t := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have hq : ContDiff ℝ ∞ (fun x : Plane => Θ (t, x)) :=
    hΘ.comp (contDiff_const.prodMk contDiff_id)
  have hr : ContDiff ℝ ∞ (fun x : Plane => JR (t, x)) :=
    hJR.comp (contDiff_const.prodMk contDiff_id)
  have hz : ContDiff ℝ ∞ (fun x : Plane => JZ (t, x)) :=
    hJZ.comp (contDiff_const.prodMk contDiff_id)
  have ibR := CIVLiftedWeakEquation.compact_ibp (μ := (volume : Measure Plane)) hψ hc hr er
  have ibZ := CIVLiftedWeakEquation.compact_ibp (μ := (volume : Measure Plane)) hψ hc hz ez
  have ibRR := CIVLiftedWeakEquation.compact_second_ibp (μ := (volume : Measure Plane)) hψ hc hq er
  have ibZZ := CIVLiftedWeakEquation.compact_second_ibp (μ := (volume : Measure Plane)) hψ hc hq ez
  simp only [spatial_directional hJR, spatial_directional hJZ,
    spatial_second hΘ] at ibR ibZ ibRR ibZZ
  have hright {f : Profile} (hf : ContDiff ℝ ∞ f) :
      Integrable (fun x => ψ x * f (t, x)) :=
    (hψ.continuous.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      hc.mul_right
  have jRR := hright (directional_smooth (directional_smooth hΘ dr) dr)
  have jZZ := hright (directional_smooth (directional_smooth hΘ dz) dz)
  have jR := hright (directional_smooth hJR dr)
  have jZ := hright (directional_smooth hJZ dz)
  have htime : (∫ x, ψ x * directional dt Θ (t, x)) =
      (∫ x, ψ x * directional dr (directional dr Θ) (t, x)) +
        δ ^ 2 * (∫ x, ψ x * directional dz (directional dz Θ) (t, x)) -
        (∫ x, ψ x * directional dr JR (t, x)) - (∫ x, ψ x * directional dz JZ (t, x)) := by
    have hp : (fun x => ψ x * directional dt Θ (t, x)) = fun x =>
        ((ψ x * directional dr (directional dr Θ) (t, x) +
          δ ^ 2 * (ψ x * directional dz (directional dz Θ) (t, x))) -
          ψ x * directional dr JR (t, x)) - ψ x * directional dz JZ (t, x) := by
      funext x
      by_cases hx : x ∈ tsupport ψ
      · have hh := heq x hx
        unfold densityResidual at hh
        linear_combination ψ x * hh
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero, zero_add, sub_zero]
    rw [hp]
    have i0 := integral_sub ((jRR.add (jZZ.const_mul (δ ^ 2))).sub jR) jZ
    have i1 := integral_sub (jRR.add (jZZ.const_mul (δ ^ 2))) jR
    have i2 := integral_add jRR (jZZ.const_mul (δ ^ 2))
    simp only [Pi.add_apply, Pi.sub_apply] at i0 i1 i2
    rw [i0, i1, i2, integral_const_mul]
  have iRR := paired_integrable hq.continuous (directional_smooth (directional_smooth hψ er) er)
    (directional_compact (directional_compact hc er) er)
  have iZZ := paired_integrable hq.continuous (directional_smooth (directional_smooth hψ ez) ez)
    (directional_compact (directional_compact hc ez) ez)
  have iR := paired_integrable hr.continuous (directional_smooth hψ er) (directional_compact hc er)
  have iZ := paired_integrable hz.continuous (directional_smooth hψ ez) (directional_compact hc ez)
  have hp : (∫ x, spatialPairing δ Θ JR JZ ψ t x) =
      (∫ x, Θ (t, x) * directional er (directional er ψ) x) +
        δ ^ 2 * (∫ x, Θ (t, x) * directional ez (directional ez ψ) x) +
        (∫ x, JR (t, x) * directional er ψ x) + (∫ x, JZ (t, x) * directional ez ψ x) := by
    have he (x : Plane) : spatialPairing δ Θ JR JZ ψ t x =
        ((Θ (t, x) * directional er (directional er ψ) x +
          δ ^ 2 * (Θ (t, x) * directional ez (directional ez ψ) x)) +
          JR (t, x) * directional er ψ x) + JZ (t, x) * directional ez ψ x := by
      unfold spatialPairing
      ring
    simp_rw [he]
    have i0 := integral_add ((iRR.add (iZZ.const_mul (δ ^ 2))).add iR) iZ
    have i1 := integral_add (iRR.add (iZZ.const_mul (δ ^ 2))) iR
    have i2 := integral_add iRR (iZZ.const_mul (δ ^ 2))
    simp only [Pi.add_apply] at i0 i1 i2
    rw [i0, i1, i2, integral_const_mul]
  have ht := hasDerivAt_observation (μ := (volume : Measure Plane)) hΘ hψ.continuous hc t
  change HasDerivAt (fun a => ∫ x, ψ x * Θ (a, x))
    (∫ x, ψ x * directional dt Θ (t, x)) t at ht
  have he : (∫ x, ψ x * directional dt Θ (t, x)) = ∫ x, spatialPairing δ Θ JR JZ ψ t x := by
    rw [htime, hp]
    simp only [dr, dz, spaceDirection, Fin.reduceEq, ite_true, ite_false, er, ez]
      at ibR ibZ ibRR ibZZ ⊢
    linear_combination -ibRR - δ ^ 2 * ibZZ - ibR - ibZ
  rw [he] at ht
  exact ht

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingTimeControl
