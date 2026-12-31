import MettapediaFourColor.StraightRouteBatch
import MettapediaFourColor.StraightDemandEscape

/-!
# Applying the short arcs in the native graph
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


open Surround Surround.Incidence EvenWheelBoundaryReading
open Port.Wheel.Parallel Port.Wheel Surround.Pay

variable (six : CubicDualInternallySixConnected G)
include g six

theorem all_routed (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    Singles.Reserved H :=
  Singles.reserve (geometry D sph (unique_edges D sph g six.1) g six)
    (last_rules D sph g six start fail) (pair_checks D sph g six start fail)
    (private_spacing D sph g six start fail) (three_selection D sph g six start fail)

theorem arc_tait (start : EraseLow H ∨ ¬CrowdedHigh H)
    (avoid : ¬Singles.ArcSupply H) : TaitColorable G := by
  by_contra fail
  exact avoid (all_routed D sph g six start fail).supply

theorem arc_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (avoid : ¬Singles.ArcSupply H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (arc_tait D sph g six (.inl (erase_single D sph g all)) avoid)

end
end Sphere
end FourColor.Augment.Local.Straight
