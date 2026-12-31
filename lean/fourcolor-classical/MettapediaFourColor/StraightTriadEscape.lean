import MettapediaFourColor.StraightTriadMobile
import MettapediaFourColor.StraightRouteEscape

/-!
# A necessary movable contact network on the actual faces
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

theorem mobile_supply (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    Singles.Flower.Mobile H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply Singles.Flower.mobile ok (last_rules D sph g six start fail)
    (pair_checks D sph g six start fail) (private_spacing D sph g six start fail)
    (three_selection D sph g six start fail)
  rcases start with erase|clear
  · exact (Plate.closedFree_of_no (fun op => fail (contract_tait D sph shared g ok erase op))).1
  exact (free_excluded D sph shared g ok clear fail).1

theorem mobile_tait (start : EraseLow H ∨ ¬CrowdedHigh H)
    (avoid : ¬Singles.Flower.Mobile H) : TaitColorable G := by
  by_contra fail
  exact avoid (mobile_supply D sph g six start fail)

theorem mobile_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (avoid : ¬Singles.Flower.Mobile H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (mobile_tait D sph g six (.inl (erase_single D sph g all)) avoid)

end
end Sphere
end FourColor.Augment.Local.Straight
