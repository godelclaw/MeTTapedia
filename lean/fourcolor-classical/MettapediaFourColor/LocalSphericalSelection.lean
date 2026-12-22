import MettapediaFourColor.LocalMinimalInput
import Mettapedia.GraphTheory.FourColor.GoertzelV24SphericalMinimalCounterexampleSelection

/-!
# The one-pair exchange and colourability of spherical maps

The forward argument selects a least map among all uncolourable bridgeless
cubic rotations. Only the least map needs to have simple graph backing.
The reverse implication records the exact strength of the exchange claim.
It is separate from the construction of the forward implication.
-/

namespace FourColor.Augment.Local
open Mettapedia.GraphTheory.FourColor
open GoertzelV24SimpleGraphTaitBridge GoertzelV24StellarTaitReduction
open GoertzelV24SphericalGraphPresentation GoertzelV24SphericalMinimalCounterexampleSelection

theorem tait_of_onePair (h : OnePair) :
    EveryBridgelessSphericalCubicTaitColorable.{0} := by
  apply everyBridgelessSphericalCubicTaitColorable_of_no_minimal
  intro V _ _ G _ data small
  exact minimal_excluded_of_pair data small h

/-- Diagnostic converse. The target colouring itself gives zero deficiency. -/
theorem onePair_iff_spherical_tait :
    OnePair ↔ EveryBridgelessSphericalCubicTaitColorable.{0} := by
  refine ⟨tait_of_onePair, ?_⟩
  intro h V _ _ G _ data sphere _ _ g _ p D a
  exact gain_of_tait g a ((rotationSystemTaitColorable_iff_graphTaitColorable data).mp
    (h data.toRotationSystem sphere))

theorem residualGain_iff_spherical_tait :
    ResidualGain ↔ EveryBridgelessSphericalCubicTaitColorable.{0} := by
  refine ⟨fun h => tait_of_onePair (onePair_of_residual h), ?_⟩
  intro h V _ _ G _ data sphere internal bound g all p D r
  exact onePair_iff_spherical_tait.mpr h G data sphere internal bound g all p D r.narrow

/-- One successful exchange principle suffices for all components.
The premise on each large component is a cyclic order at every vertex,
with Euler characteristic two for its face orbits. -/
theorem spherical_four_of_residual (h : ResidualGain) :
    SphericalFourColorStatement.{0} :=
  sphericalFourColorStatement_of_tait (tait_of_onePair (onePair_of_residual h))

end FourColor.Augment.Local
