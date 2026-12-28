import MettapediaFourColor.LocalPortBatchSupply
import MettapediaFourColor.StraightPolePhaseGain

/-!
# Cut paths and two-sided odd walks on the actual dual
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

open Chamber.Layer Chamber.Layer.Batch

def BatchSupply {U : Type} [Fintype U] [DecidableEq U] {J : SimpleGraph U} [J.LocallyFinite]
    (T : Data J) := PhaseSupply T ∧ OddSupply J

include g

theorem batch_supply (six : CubicDualInternallySixConnected G)
    (erase : EraseLow H) (fail : ¬TaitColorable G) :
    BatchSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  refine ⟨phase_supply D sph g six erase fail,odd_supply erase ?_⟩
  rintro ⟨q,proper⟩
  exact fail (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
include state

theorem cut_gain {J : SimpleGraph (Face D)} {p : Face D → Ink}
    {d : Ink} {b : Face D → F2} (sub : J ≤ H) (hp : Vertex.Proper J p)
    (u : d ≠ 0) (path : Batch.Path J (cut d p) b) (ok : Viable H b) :
    ∃ q, Better G r q := by
  obtain ⟨q,_,proper⟩ := from_path sub hp u path ok
  exact gain_of_tait g state (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem side_gain {x : Face D} {p : Face D → Ink} {d : Ink} {b : Face D → F2} {s : F2}
    (hp : Vertex.Proper (Hole H x) p)
    (u : d ≠ 0) (path : Batch.Path (Hole H x) (cut d p) b)
    (free : ¬OddPair H x b s) : ∃ q, Better G r q := by
  obtain ⟨q,_,proper⟩ := site_repair hp u path free
  exact gain_of_tait g state (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

end
end Sphere
end FourColor.Augment.Local.Straight
