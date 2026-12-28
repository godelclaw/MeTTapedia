import MettapediaFourColor.StraightPoleStemSet
import MettapediaFourColor.StraightPoleSparseFourRemaining
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleSoleGain

/-!
# A pentagon cluster needs a neighbour of degree at least eight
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

theorem no_double_move (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ¬DoubleMove (geometry D sph (unique_edges D sph g six.1) g six) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  intro test
  obtain ⟨q,proper⟩ := double_move_field ok (low_arcs (actual D sph shared g ok) erase)
    (arc_disks D sph shared g ok) test
  exact fail (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem cluster_of_failure (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ClusterBound H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply cluster_bound ok (guards_of_erase D sph g six erase fail) _
    (no_double_move D sph g six erase fail)
  intro win
  exact fail (small_move_tait D sph shared g ok (low_wheels (actual D sph shared g ok) erase) win)

theorem cluster_tait (erase : EraseLow H) {s : Finset _}
    (connected : ((H).induce (s : Set _)).Preconnected)
    (five : ∀ x ∈ s, (H).degree x = 5) (low : ∀ x ∈ s, ¬ SeesEight H x)
    (size : 5 ≤ s.card) : TaitColorable G := by
  by_contra fail
  have := cluster_of_failure D sph g six erase fail s connected five low
  omega

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (state : Narrow G r U)
include all state

theorem large_cluster_gain (bad : ¬ClusterBound H) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  exact of_not_not fun fail => bad (cluster_of_failure D sph g six (erase_single D sph g all) fail)

end
end Sphere
end FourColor.Augment.Local.Straight
