import MettapediaFourColor.StraightPolePentagonCore
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleSoleGain

/-!
# A surviving branch or excess pentagon edges give a native improvement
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

theorem pruned_of_failure (erase : EraseLow H) (fail : ¬TaitColorable G) : Pruned H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply branch_leaf ok (guards_of_erase D sph g six erase fail)
  intro win
  exact fail (small_move_tait D sph shared g ok (low_wheels (actual D sph shared g ok) erase) win)

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (state : Narrow G r U)
include all state

theorem unpruned_gain (bad : ¬Pruned H) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  exact of_not_not fun fail => bad (pruned_of_failure D sph g six (erase_single D sph g all) fail)

variable (s : Finset (Face D)) (five : ∀ p ∈ s, (dual D sph).degree p = 5)
include five

theorem cluster_gain
    (excess : 2 * s.card + (s.filter fun p => SeesEight H p).card <
      ∑ p ∈ s, (inFive H s p).card) : ∃ q, Better G r q :=
  unpruned_gain D sph g six all state fun h =>
    excess.not_ge (inFive_total s h five)

theorem pentagon_core_gain (continued : ∀ y ∈ s, 2 ≤ (atFives H y).card)
    {p : Face D} (mem : p ∈ s) (low : ¬SeesEight H p) (many : 3 ≤ (inFive H s p).card) :
    ∃ q, Better G r q :=
  unpruned_gain D sph g six all state fun h =>
    many.not_gt (Nat.lt_succ_of_le (inFive_core s h five continued mem low))

end
end Sphere
end FourColor.Augment.Local.Straight
