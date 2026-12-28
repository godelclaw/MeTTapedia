import MettapediaFourColor.StraightPoleCrowdedAllocation
import MettapediaFourColor.StraightPoleWingsGain
import MettapediaFourColor.StraightPoleGuards

/-!
# A failure of allocation supplies a repair somewhere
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

theorem allocation_of_failure (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ¬ OppositeWings H ∧ CrowdedApart H ∧ Allocated H := by
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have stop : ¬OppositeWings H := fun hit => fail (wings_of_erase D sph g six erase hit)
  have h := guards_of_erase D sph g six erase fail
  exact ⟨stop,crowded_apart ok h stop,allocate ok h stop⟩

theorem allocation_tait (erase : EraseLow H)
    (miss : ¬(¬OppositeWings H ∧ CrowdedApart H ∧ Allocated H)) : TaitColorable G := by
  by_contra fail
  exact miss (allocation_of_failure D sph g six erase fail)

variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  {r : V → F2} {U : Finset V} (state : Narrow G r U)
include all state

theorem crowded_pair_gain {a b} (l : Surround.Crowded H a) (v : Surround.Crowded H b) (e : (H).Adj a b) :
    ∃ q, Better G r q :=
  gain_of_tait g state (allocation_tait D sph g six (erase_single D sph g all)
    (fun p => p.2.1 l v e))

theorem allocation_gain (miss : ¬Allocated H) : ∃ q, Better G r q :=
  gain_of_tait g state (allocation_tait D sph g six (erase_single D sph g all)
    (fun p => miss p.2.2))

end
end Sphere
end FourColor.Augment.Local.Straight
