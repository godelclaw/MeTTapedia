import MettapediaFourColor.StraightBorderResidual
import MettapediaFourColor.StraightBranchReliefEuler

/-!
# Repair when few pentagons meet hexagons or heptagons

Both the occurrence theorem and its native consumption work without
a bound on the number, degrees or arrangement of the larger faces.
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

theorem relief_supply
    (few : Relief.meet H < 24 + 2 * (Relief.sevens H).card + Relief.longRims H) :
    let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    HasWindow S ∨ Plate.Supplies S :=
  Relief.find (geometry D sph (unique_edges D sph g six.1) g six)
    (direction_balance D sph g six) few

theorem relief_constraints (erase : EraseLow H) (fail : ¬TaitColorable G) :
    let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    120 + 5 * (Relief.longRims H : ℤ) ≤ Relief.leftOver S ∧
      24 + 2 * (Relief.sevens H).card + Relief.longRims H ≤ Relief.meet H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have off : ¬ Plate.Supplies (Port.Height.Flood.turn D sph shared) :=
    fun kit => fail (contract_tait D sph shared g ok erase kit)
  have shut : ¬ HasWindow (Port.Height.Flood.turn D sph shared) :=
    fun win => fail (window_tait D sph shared g ok
      (low_open_of_erase (actual D sph shared g ok) erase) win)
  have balance := direction_balance D sph g six
  exact ⟨Relief.forced ok off shut balance, Relief.necessary ok off shut balance⟩

theorem relief_tait (erase : EraseLow H)
    (few : Relief.meet H < 24 + 2 * (Relief.sevens H).card + Relief.longRims H) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  rcases relief_supply D sph g six few with win | disk
  · exact window_tait D sph shared g ok (low_open_of_erase (actual D sph shared g ok) erase) win
  exact contract_tait D sph shared g ok erase disk

theorem relief_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : Relief.meet H < 24 + 2 * (Relief.sevens H).card + Relief.longRims H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (relief_tait D sph g six (erase_single D sph g all) few)

end
end Sphere
end FourColor.Augment.Local.Straight
