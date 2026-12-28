import MettapediaFourColor.StraightBranchResidual
import MettapediaFourColor.StraightBranchWideEuler

/-!
# Large neighbours can occur at arbitrary single and paired pentagons

Only members of triangles of pentagons have restricted neighbours.
A surviving obstruction must have at least thirty contacts with hexagons.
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

open Hinge.Branch

include g geo in
theorem contract_tait (erase : EraseLow H) (op : Plate.Supplies R) : TaitColorable G := by
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  obtain ⟨_, law, z, chart | chart⟩ := op
  · have disk := plate_divides D sph uniq g geo chart law.room law.joined
    obtain ⟨_, _, _, _, proper⟩ := law.use geo chart disk erase
    exact read.colour sph g proper
  have disk := plate_divides D sph uniq g geo (chart.backwards law.mirrored)
    law.reverse law.backward
  obtain ⟨_, _, _, _, proper⟩ :=
    law.use (Plate.reflect_geo geo) chart (Plate.back_disk disk) erase
  exact read.colour sph g proper

variable (six : CubicDualInternallySixConnected G)
include g six

theorem wide_constraints (erase : EraseLow H) (clean : RegularAtTriangles H)
    (fail : ¬TaitColorable G) :
    let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    Branch.Clear S ∧ ¬Plate.Supplies S ∧ 120 + 6 * Wide.surplus H ≤ Wide.exposure H ∧
      30 ≤ Wide.contacts H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have no := hinge_still D sph g six erase fail
  have blocked : ¬SmallMove ok := fun win =>
    fail (small_move_tait D sph shared g ok (low_wheels (actual D sph shared g ok) erase) win)
  have clear : Branch.Clear (Port.Height.Flood.turn D sph shared) :=
    ⟨Branch.shape ok no.guards blocked, no,
     fun op => fail (branch_opening D sph shared g ok erase (.inl op)),
     fun op => fail (branch_opening D sph shared g ok erase (.inr op))⟩
  have off : ¬Plate.Supplies (Port.Height.Flood.turn D sph shared) :=
    fun kit => fail (contract_tait D sph shared g ok erase kit)
  exact ⟨clear, off, Wide.forced ok clear clean off, Wide.thirty ok clear clean off⟩

theorem wide_tait (erase : EraseLow H) (clean : RegularAtTriangles H)
    (few : Wide.contacts H < 30) : TaitColorable G := by
  by_contra fail
  exact (not_le_of_gt few) (wide_constraints D sph g six erase clean fail).2.2.2

theorem wide_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (clean : RegularAtTriangles H) (few : Wide.contacts H < 30) : ∃ q, Better G r q :=
  gain_of_tait g state (wide_tait D sph g six (erase_single D sph g all) clean few)

end
end Sphere
end FourColor.Augment.Local.Straight
