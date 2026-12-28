import MettapediaFourColor.StraightPoleLastStart
import MettapediaFourColor.StraightPoleStripRules
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Supply the strip laws from a shared exterior or from the reduced sphere
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

open Port.Wheel.Parallel RimWord Surround ExceptionalOverlap ExceptionalCoreCollision
open BentStrip Port.Height PlanarCuts
variable (six : CubicDualInternallySixConnected G)
include g six

set_option maxHeartbeats 2600000 in
theorem strip_rules (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    StripRules (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  have arcs : LowArcs H := by
    rcases start with erase|clear
    · exact low_arcs st erase
    exact fun _ _ _ e _ _ _ => arc_field ok st clear e
  have laws := last_rules D sph g six start fail
  refine ⟨laws,low_protected D sph g six arcs fail,?_,?_,?_,?_,?_,?_⟩
  · intro z chart
    exact fail (capped_tait D sph shared g ok start laws.cov chart
      Stair.room Stair.connected
      (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
      (by decide +kernel) (Stair.repair ok chart))
  · intro z chart
    exact fail (capped_tait D sph shared g ok start laws.cov chart
      Tip.room Tip.connected
      (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
      (by decide +kernel) (Tip.repair ok chart))
  · intro z chart
    exact fail (capped_tait D sph shared g ok start laws.cov chart
      Turn.room Turn.connected
      (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
      (by decide +kernel) (Turn.repair ok chart))
  · intro z chart
    exact fail (capped_tait D sph shared g ok start laws.cov chart
      Hook.room Hook.connected
      (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
      (by decide +kernel) (Hook.repair ok chart))
  · intro z chart
    exact fail (capped_back D sph shared g ok start laws.cov chart
      Stair.mirrors Stair.backRoom Stair.backConnected
      (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
      (by decide +kernel) (Stair.repair (Plate.reflect_geo ok) chart))
  · intro z chart
    exact fail (capped_back D sph shared g ok start laws.cov chart
      Hook.mirrors Hook.backRoom Hook.backConnected
      (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
      (by decide +kernel) (Hook.repair (Plate.reflect_geo ok) chart))

end
end Sphere
end FourColor.Augment.Local.Straight
