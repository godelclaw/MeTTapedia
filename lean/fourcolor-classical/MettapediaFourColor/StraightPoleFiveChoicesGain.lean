import MettapediaFourColor.StraightPoleThreeChoices
import MettapediaFourColor.StraightPoleFiveSparse
import MettapediaFourColor.StraightPoleNineLargeGain
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleSoleGain

/-!
# A native improvement unless five sparse large vertices can be separated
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

theorem sparse_five_of_failure (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ∃ t ⊆ sparseLarge H, Separate H t ∧ 5 ≤ t.card :=
  Balance.five_sparse (geometry D sph (unique_edges D sph g six.1) g six)
    (guards_of_erase D sph g six erase fail) (fun t => fail (sole_turn_tait D sph g six erase t))
    (quiet_of_erase D sph g six erase fail)

theorem four_choices_tait (erase : EraseLow H) (small : ChoiceLimit H 4) :
    TaitColorable G := by
  by_contra fail
  obtain ⟨t,m,h,k⟩ := sparse_five_of_failure D sph g six erase fail
  exact Nat.not_succ_le_self 4 (k.trans (small t (m.trans (Finset.filter_subset _ _)) h))

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (state : Narrow G r U)
include all state

theorem four_choices_gain (small : ∀ t ⊆ sparseLarge H, Separate H t → t.card ≤ 4) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  obtain ⟨t,m,h,k⟩ := sparse_five_of_failure D sph g six (erase_single D sph g all) fail
  exact Nat.not_succ_le_self 4 (k.trans (small t m h))

end
end Sphere
end FourColor.Augment.Local.Straight
