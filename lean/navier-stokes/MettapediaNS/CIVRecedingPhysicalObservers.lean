import MettapediaNS.CIVRecedingCompressionLimit
import MettapediaNS.CIVRecedingPrices

/-!
# Physical meaning of the four receding meridional observers

The translated observers equal ell squared times the four original
meridional derivatives and radial coefficient. Neighbourhood agreement
preserves these genuine derivatives, rather than independent jet data.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingPhysicalObservers

open Set Filter Function
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVRawCirculationRescaling CIVRecedingEquation CIVRecedingCompressionLimit
open CIVPrelimitComponentBounds
open scoped Topology ContDiff

/-- The physical compression quantities used in the geometric estimate,
including the true radial coefficient at the axis. -/
def physicalMeridionalSize (v : VelocityField) (p : ProfilePoint) : ℝ :=
  |directional (spaceDirection 1) (component v 2) p| +
    |CIVActualPotentialEquation.radialCoefficient v p| +
    |directional (spaceDirection 0) (component v 0) p| +
    |directional (spaceDirection 1) (component v 0) p|

def normalizedMeridionalSize (v : VelocityField) (ℓ δ a c : ℝ) (p : ProfilePoint) : ℝ :=
  meridionalSize (translate a (scaled ℓ δ c ℓ (component v 0)))
    (translate a (scaled ℓ δ c (ℓ * δ) (component v 2))) δ a p

/-- The full physical observer depends only on the same local velocity
germ, including its actual derivatives and the radial axis coefficient. -/
theorem physicalMeridionalSize_congr {u v : VelocityField} {p : ProfilePoint}
    (heq : u =ᶠ[𝓝 (p.1, pack p.2.1 0 p.2.2)] v) :
    physicalMeridionalSize u p = physicalMeridionalSize v p := by
  have h0 := CIVMeridianProfiles.component_eventuallyEq (p := p) heq 0
  have h2 := CIVMeridianProfiles.component_eventuallyEq (p := p) heq 2
  have hq := CIVSmoothAxisDivision.axisQuotient_eventuallyEq h0
  unfold physicalMeridionalSize CIVActualPotentialEquation.radialCoefficient
  rw [(directional_eventuallyEq h2 1).eq_of_nhds, hq.eq_of_nhds,
    (directional_eventuallyEq h0 0).eq_of_nhds, (directional_eventuallyEq h0 1).eq_of_nhds]

/-- Away from the actual axis, the four translated observers are
precisely the original physical quantities with their common ell-squared
factor. In particular the last observer is delta times V_Z. -/
theorem normalizedMeridionalSize_eq_scaled {v : VelocityField}
    (hv : ContDiff ℝ ∞ v) {ℓ δ a c : ℝ} {p : ProfilePoint}
    (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) (hR : p.2.1 + a ≠ 0) :
    normalizedMeridionalSize v ℓ δ a c p =
      ℓ ^ 2 * physicalMeridionalSize v (sample ℓ δ c (p + (0, (a, 0)))) := by
  have hd (b : ℝ) (i : Fin 3) (j : Fin 2) :
      directional (spaceDirection j) (translate a (scaled ℓ δ c b (component v i))) p =
        b * spaceScale ℓ δ j * directional (spaceDirection j) (component v i)
          (sample ℓ δ c (p + (0, (a, 0)))) := by
    rw [directional_translate (scaled_smooth (CIVMeridianProfiles.component_smooth hv i) _ _ _ _)]
    exact directional_scaled ((CIVMeridianProfiles.component_smooth hv i).differentiable
      (by simp) _) j
  have hratio : translate a (scaled ℓ δ c ℓ (component v 0)) p / (p.2.1 + a) =
      ℓ ^ 2 * CIVActualPotentialEquation.radialCoefficient v
        (sample ℓ δ c (p + (0, (a, 0)))) := by
    simp only [translate, scaled, CIVActualPotentialEquation.radialCoefficient,
      CIVSwirlAxisBound.axisQuotient, sample, Prod.add_def,
      add_zero, mul_ne_zero hℓ hR, ite_false]
    field_simp
  have ha : ℓ * δ * spaceScale ℓ δ 1 = ℓ ^ 2 := by
    simp only [spaceScale, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    field_simp
  have hr : ℓ * spaceScale ℓ δ 0 = ℓ ^ 2 := by simp [spaceScale, pow_two]
  have hz : δ * (ℓ * spaceScale ℓ δ 1) = ℓ ^ 2 := by
    simp only [spaceScale, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    field_simp
  unfold normalizedMeridionalSize meridionalSize physicalMeridionalSize
  rw [hd (ℓ * δ) 2 1, hd ℓ 0 0, hd ℓ 0 1, hratio, ha, hr,
    show δ * (ℓ * spaceScale ℓ δ 1 * directional (spaceDirection 1) (component v 0)
      (sample ℓ δ c (p + (0, (a, 0))))) = ℓ ^ 2 *
        directional (spaceDirection 1) (component v 0) (sample ℓ δ c (p + (0, (a, 0)))) by
      rw [← mul_assoc, hz]]
  simp only [abs_mul, abs_of_nonneg (sq_nonneg ℓ)]
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingPhysicalObservers
