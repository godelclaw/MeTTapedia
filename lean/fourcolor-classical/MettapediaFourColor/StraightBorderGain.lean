import MettapediaFourColor.StraightWideResidual
import MettapediaFourColor.StraightBranchBorderEuler

/-!
# Where pentagons of arbitrary surroundings can leave unpaid curvature

Count every pentagon-to-hexagon edge and every incidence between
a pentagon in a triangle of pentagons and a vertex of degree eight
through fourteen. Fewer than twenty give a complete colouring.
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

variable (six : CubicDualInternallySixConnected G)
include g six

theorem border_constraints (erase : EraseLow H) (fail : ¬TaitColorable G) :
    let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    Branch.Clear S ∧ ¬Plate.Supplies S ∧ 120 ≤ Border.risk H ∧ 20 ≤ Border.incidences H := by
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
  exact ⟨clear, off, Border.forced ok clear blocked off, Border.twenty ok clear blocked off⟩

theorem border_tait (erase : EraseLow H) (few : Border.risk H < 120) : TaitColorable G := by
  by_contra fail
  exact (not_le_of_gt few) (border_constraints D sph g six erase fail).2.2.1

theorem border_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : Border.risk H < 120) : ∃ q, Better G r q :=
  gain_of_tait g state (border_tait D sph g six (erase_single D sph g all) few)

theorem nineteen_contacts (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : Border.incidences H < 20) : ∃ q, Better G r q := by
  apply border_gain D sph g six all state
  have bound := Border.upper (G := H)
  omega

end
end Sphere
end FourColor.Augment.Local.Straight
