import MettapediaFourColor.ReferenceRotationSphere
import MettapediaFourColor.SourceTaitInverse
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry

/-! # Strict descent in the reference realization -/

namespace FourColor.ReferenceRotationRealization

open Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
  (plain : G.Plain) (loopless : G.Loopless) (point : D)

attribute [local instance] primalAdj

section Smaller
variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
  (small : RotationSystem.{0,0,0} W E)

/-- The physical induction class gives exactly the reference's admissibility
predicate, including plainness and the bound on node periods. -/
theorem sourceMap_admitted (h : BridgelessSphericalCubicMapData small) :
    (SourceConstruction.sourceMap small).PlanarBridgelessPlainPrecubic := by
  have rotate : small.rho ^ 3 = 1 := by
    ext d
    exact SourceConstruction.rho_three h.spherical.cubic h.vertexRotationCyclic d
  have nodePow : (SourceConstruction.sourceMap small).node ^ 3 = 1 := by
    change (small.rho⁻¹) ^ 3 = 1
    rw [inv_pow, rotate, inv_one]
  refine ⟨⟨⟨SourceConstruction.sourceMap_planar h, SourceConstruction.sourceMap_bridgeless h⟩,
    ⟨small.alpha_involutive, small.alpha_fixfree⟩⟩, ?_⟩
  intro d
  apply Function.IsPeriodicPt.minimalPeriod_le (by decide : 0 < 3)
  change ((SourceConstruction.sourceMap small).node ^ 3) d = d
  rw [nodePow]
  rfl

omit plain loopless in
/-- Reference minimality colours every strictly smaller physical cubic map.
The result is an actual edge-colouring witness on the candidate's carrier. -/
theorem minimal_smaller_tait (minimal : G.MinimalCounterExample) (point : D)
    (h : BridgelessSphericalCubicMapData small)
    (strict : Fintype.card W < Fintype.card (Orbit G.node)) :
    RotationSystemTaitColorable small := by
  have descent := strict_dart_descent G minimal point small h.spherical.cubic strict
  obtain ⟨k, hk⟩ := minimal.minimal (SourceConstruction.sourceMap small)
    (sourceMap_admitted small h) descent
  exact ⟨SourceConstruction.taitColoring h.spherical.cubic h.vertexRotationCyclic hk,
    SourceConstruction.taitColoring_nonzero h.spherical.cubic h.vertexRotationCyclic hk⟩

end Smaller

end
end FourColor.ReferenceRotationRealization
