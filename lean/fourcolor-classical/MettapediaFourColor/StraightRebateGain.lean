import MettapediaFourColor.StraightRebateCapacity
import MettapediaFourColor.StraightCrownErase
import MettapediaFourColor.StraightSoleEscape
import MettapediaFourColor.StraightPoleLastStart
import MettapediaFourColor.StraightWideGain

/-!
# The paired-sector bound for the actual dual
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
open Pay.Angle.Isolated

/-- A failed erasure induction needs this much capacity in the actual
large-vertex graph of the dual. No assumption on a choice of contacts. -/
theorem rebate_required (erase : EraseLow H) (fail : ¬TaitColorable G) :
    46080 ≤ Rebate.capacity H (LargeFaces H) := by
  rw [Rebate.capacity_eq]
  exact Rebate.demand (geometry D sph (unique_edges D sph g six.1) g six)
    (guards_of_erase D sph g six erase fail) (last_rules D sph g six (.inl erase) fail)
    (fun t => fail (sole_turn_tait D sph g six erase t)) (quiet_of_erase D sph g six erase fail)
    (fun op => fail (contract_tait D sph (unique_edges D sph g six.1) g
      (geometry D sph (unique_edges D sph g six.1) g six) erase op))
    (private_spacing D sph g six (.inl erase) fail)
    (no_crown D sph (unique_edges D sph g six.1) g
      (geometry D sph (unique_edges D sph g six.1) g six) (.inl erase) fail)

theorem low_rebate_tait (erase : EraseLow H) (small : Rebate.capacity H (LargeFaces H) < 46080) :
    TaitColorable G := by
  by_contra fail
  exact small.not_ge (rebate_required D sph g six erase fail)

variable {r : V → F2} {U : Finset V}

theorem rebate_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (small : Rebate.capacity H (LargeFaces H) < 46080) :
    ∃ q, Better G r q :=
  gain_of_tait g state (low_rebate_tait D sph g six (erase_single D sph g all) small)


end
end Sphere
end FourColor.Augment.Local.Straight
