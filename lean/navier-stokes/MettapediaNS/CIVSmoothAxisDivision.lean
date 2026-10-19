import MettapediaNS.CIVAngularSmooth
import MettapediaNS.CIVSwirlAxisBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth radial division with the actual axis derivative

Integrating the radial derivative along a segment constructs smooth
division by signed radius for a field vanishing on the axis. It agrees
with the derivative-valued quotient already used by the swirl-source
bound. Odd radial components give even quotients. This does not assert
that an even function of radius is smooth in radial energy at the axis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSmoothAxisDivision

open Set Filter Function MeasureTheory
open CIVCirculation CIVPartialDiffusion CIVComponentRescaling CIVSwirlAxisBound
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open scoped Topology ContDiff

/-- The radius moves along a segment while time and axial position
retain their original shared values. -/
def segmentPoint (θ : ℝ) (p : ProfilePoint) : ProfilePoint := (p.1, (θ * p.2.1, p.2.2))

def quotientIntegral (f : Profile) : Profile := fun p =>
  ∫ θ in (0 : ℝ)..1, directional (spaceDirection 0) f (segmentPoint θ p)

/-- Smoothness includes the axis and all time/axial parameters. -/
theorem quotientIntegral_smooth {f : Profile} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (quotientIntegral f) := by
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ProfilePoint =>
      directional (spaceDirection 0) f (segmentPoint p.1 p.2)) := by
    apply (directional_smooth hf (spaceDirection 0)).comp
    unfold segmentPoint
    fun_prop
  rw [← contDiffOn_univ]
  exact CIVCompactIntegral.contDiffOn_parametric_intervalIntegral isOpen_univ zero_le_one ⊤
    hG.contDiffOn

/-- The fundamental theorem of calculus proves reconstruction, not
just a bound for an independently defined quotient. -/
theorem radius_mul_quotientIntegral {f : Profile} (hf : ContDiff ℝ ∞ f) (p : ProfilePoint) :
    p.2.1 * quotientIntegral f p = f p - f (p.1, (0, p.2.2)) := by
  have hc (θ : ℝ) : HasDerivAt (fun a => segmentPoint a p)
      (p.2.1 • spaceDirection 0) θ := by
    simpa [segmentPoint, spaceDirection, Prod.smul_mk, smul_eq_mul] using
      (hasDerivAt_const θ p.1).prodMk
        (((hasDerivAt_id θ).mul_const p.2.1).prodMk (hasDerivAt_const θ p.2.2))
  have hd (θ : ℝ) : HasDerivAt (fun a => f (segmentPoint a p))
      (p.2.1 * directional (spaceDirection 0) f (segmentPoint θ p)) θ := by
    convert! ((hf.differentiable (by simp) (segmentPoint θ p)).hasFDerivAt.comp_hasDerivAt θ (hc θ))
      using 1
    simp only [map_smul, smul_eq_mul, directional]
  have hi : IntervalIntegrable
      (fun θ => p.2.1 * directional (spaceDirection 0) f (segmentPoint θ p)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply continuous_const.mul
    apply (directional_smooth hf (spaceDirection 0)).continuous.comp
    unfold segmentPoint
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) hi
  simpa only [intervalIntegral.integral_const_mul, quotientIntegral, segmentPoint,
    one_mul, zero_mul] using h

theorem quotientIntegral_axis (f : Profile) (t z : ℝ) :
    quotientIntegral f (t, (0, z)) = directional (spaceDirection 0) f (t, (0, z)) := by
  simp [quotientIntegral, segmentPoint]

/-- The constructed smooth quotient has exactly the derivative-valued
axis value used in the existing source consumer. -/
theorem quotientIntegral_eq_axisQuotient {f : Profile} (hf : ContDiff ℝ ∞ f)
    (haxis : ∀ t z, f (t, (0, z)) = 0) (p : ProfilePoint) :
    quotientIntegral f p = axisQuotient f p := by
  by_cases hR : p.2.1 = 0
  · rcases p with ⟨t, R, z⟩
    dsimp at hR
    subst R
    simpa only [axisQuotient, ite_true] using quotientIntegral_axis f t z
  · have hh := radius_mul_quotientIntegral hf p
    rw [haxis, sub_zero] at hh
    simp only [axisQuotient, ite_eq_right hR]
    exact (eq_div_iff hR).mpr (by nlinarith [hh])

/-- Division of an odd component gives an even smooth coefficient,
with no deletion of the axis. -/
theorem quotientIntegral_even {f : Profile} (hf : ContDiff ℝ ∞ f)
    (hodd : ∀ p : ProfilePoint, f (p.1, (-p.2.1, p.2.2)) = -f p) (p : ProfilePoint) :
    quotientIntegral f (p.1, (-p.2.1, p.2.2)) = quotientIntegral f p := by
  have haxis (t z : ℝ) : f (t, (0, z)) = 0 := by
    have hh := hodd (t, (0, z))
    simp only [neg_zero] at hh
    linarith
  rw [quotientIntegral_eq_axisQuotient hf haxis, quotientIntegral_eq_axisQuotient hf haxis]
  by_cases hR : p.2.1 = 0
  · rcases p with ⟨t, R, z⟩
    dsimp at hR
    subst R
    simp only [neg_zero]
  · simp only [axisQuotient, neg_eq_zero, ite_eq_right hR, hodd p]
    ring

/-- Equality on a neighbourhood preserves the quotient and its axis
derivative on a neighbourhood. Pointwise matching alone would fail. -/
theorem axisQuotient_eventuallyEq {f g : Profile} {p : ProfilePoint}
    (hfg : f =ᶠ[𝓝 p] g) : axisQuotient f =ᶠ[𝓝 p] axisQuotient g := by
  filter_upwards [hfg, hfg.fderiv (𝕜 := ℝ)] with q hq hd
  unfold axisQuotient directional
  split_ifs <;> first | rw [hd] | rw [hq]

end Mettapedia.FluidDynamics.NavierStokes.CIVSmoothAxisDivision
