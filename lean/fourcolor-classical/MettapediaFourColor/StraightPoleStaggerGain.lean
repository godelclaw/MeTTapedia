import MettapediaFourColor.StraightPolePairValue
import MettapediaFourColor.StraightPolePruned
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleSoleGain

/-!
# A tight link and one arc in the adjacent link suffice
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

open Surround Port.Wheel
variable (six : CubicDualInternallySixConnected G)
include g six

theorem no_open_move (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ¬OpenMove (geometry D sph (unique_edges D sph g six.1) g six) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  intro test
  obtain ⟨q,proper⟩ := open_move_field ok (low_arcs (actual D sph shared g ok) erase)
    (arc_disks D sph shared g ok) test
  exact fail (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem no_stagger_contact (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ¬StaggerContact (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  rintro ⟨a,b,star,ab,seven,side⟩
  exact no_open_move D sph g six erase fail
    (stagger_open (geometry D sph _ g six) star ab seven side)

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (state : Narrow G r U)
include all state

theorem stagger_contact_gain
    (hit : StaggerContact (Port.Height.Flood.turn D sph (unique_edges D sph g six.1))) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  exact of_not_not fun fail => no_stagger_contact D sph g six (erase_single D sph g all) fail hit

theorem light_pair_gain {a b : Face D} (ab : (H).Adj a b) (ha : 7 ≤ (H).degree a)
    (hb : 7 ≤ (H).degree b) (light : valueAt H a + valueAt H b ≤ 450) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  have erase := erase_single D sph g all
  have : 451 ≤ valueAt H a + valueAt H b :=
    pair_value (geometry D sph (unique_edges D sph g six.1) g six)
      (guards_of_erase D sph g six erase fail) (fun t => fail (sole_turn_tait D sph g six erase t))
      (no_open_move D sph g six erase fail) ab ha hb
  omega

end
end Sphere
end FourColor.Augment.Local.Straight
