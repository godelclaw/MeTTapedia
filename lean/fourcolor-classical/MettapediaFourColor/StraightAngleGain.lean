import MettapediaFourColor.StraightAngleCapacity
import MettapediaFourColor.StraightWideGain

/-!
# The angle bound for the actual dual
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


open Surround Port.Wheel Surround.EndCount

variable (six : CubicDualInternallySixConnected G)
include g six

open Pay

/-- A failed erasure induction needs this much capacity in the actual
large-vertex graph of the dual. No assumption on a choice of contacts. -/
theorem angle_required (erase : EraseLow H) (fail : ¬TaitColorable G) :
    480 ≤ Angle.capacity H (LargeFaces H) := by
  rw [Angle.capacity_eq]
  exact Angle.demand (geometry D sph (unique_edges D sph g six.1) g six)
    (guards_of_erase D sph g six erase fail)
    (fun t => fail (sole_turn_tait D sph g six erase t)) (quiet_of_erase D sph g six erase fail)
    (fun op => fail (contract_tait D sph (unique_edges D sph g six.1) g
      (geometry D sph (unique_edges D sph g six.1) g six) erase op))

theorem low_angle_tait (erase : EraseLow H) (small : Angle.capacity H (LargeFaces H) < 480) :
    TaitColorable G := by
  by_contra fail
  exact small.not_ge (angle_required D sph g six erase fail)

variable {r : V → F2} {U : Finset V}

theorem angle_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (small : Angle.capacity H (LargeFaces H) < 480) :
    ∃ q, Better G r q :=
  gain_of_tait g state (low_angle_tait D sph g six (erase_single D sph g all) small)


end
end Sphere
end FourColor.Augment.Local.Straight
