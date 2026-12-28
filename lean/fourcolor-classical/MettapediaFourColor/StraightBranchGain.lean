import MettapediaFourColor.StraightHingeResidual
import MettapediaFourColor.StraightBranchBalance

/-!
# No branch bound at pentagons touching only pentagons and heptagons

Both diagrams use a field supplied by erasing one low vertex. At the
fringe its values on the rest of the disk restrict the initial words.
Across a span an arbitrary proper exterior suffices.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
open Port.Wheel.Parallel.Junction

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

open Surround

open Hinge Port.Wheel

include g geo in
theorem branch_opening (erase : EraseLow H)
    (op : Branch.Repair R ∨ Branch.Repair (Plate.reflect R)) :
    TaitColorable G := by
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  rcases op with (⟨z, chart⟩ | ⟨z, chart⟩) | ⟨z, chart⟩ | ⟨z, chart⟩
  · obtain ⟨_, _, _, _, proper⟩ := Fringe.repair geo chart
      (plate_divides D sph uniq g geo chart Fringe.room Fringe.connected) erase
    exact read.colour sph g proper
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 10) (1 : Fin 10)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    obtain ⟨_, _, proper⟩ := WideSpan.repair geo chart
      (plate_divides D sph uniq g geo chart WideSpan.room WideSpan.connected) field
    exact read.colour sph g proper
  · have disk := plate_divides D sph uniq g geo (chart.backwards Fringe.mirrors)
      Fringe.backRoom Fringe.backConnected
    obtain ⟨_, _, _, _, proper⟩ :=
      Fringe.repair (Plate.reflect_geo geo) chart (Plate.back_disk disk) erase
    exact read.colour sph g proper
  obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 10) (1 : Fin 10)
    (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
  have disk := plate_divides D sph uniq g geo (chart.backwards WideSpan.mirrors)
    WideSpan.backRoom WideSpan.backConnected
  obtain ⟨_, _, proper⟩ := WideSpan.repair (Plate.reflect_geo geo) chart
    (Plate.back_disk disk) field
  exact read.colour sph g proper

variable (six : CubicDualInternallySixConnected G)
include g six

theorem branch_tait (erase : EraseLow H) (clean : Branch.RegularAtFives H) :
    TaitColorable G := by
  by_contra fail
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have no := hinge_still D sph g six erase fail
  have blocked : ¬SmallMove ok := fun win =>
    fail (small_move_tait D sph shared g ok (low_wheels (actual D sph shared g ok) erase) win)
  exact Branch.impossible ok ⟨Branch.shape ok no.guards blocked
    (fun p dp _ => clean p dp), no,
    fun op => fail (branch_opening D sph shared g ok erase (.inl op)),
    fun op => fail (branch_opening D sph shared g ok erase (.inr op))⟩ clean

theorem branch_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (clean : Branch.RegularAtFives H) : ∃ q, Better G r q :=
  gain_of_tait g state (branch_tait D sph g six (erase_single D sph g all) clean)

end
end Sphere
end FourColor.Augment.Local.Straight
