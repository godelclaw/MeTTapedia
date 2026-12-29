import MettapediaFourColor.StraightMixResidual
import MettapediaFourColor.StraightBranchAxisEuler

/-!
# Using a geometric contact at a crowded seven or a low edge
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


theorem axis_supply
    (few : 2 * Wide.contacts H + (Axis.bad H).card < 48 + 2 * Relief.longRims H) :
    let S := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    ¬Still S ∨ Plate.Supplies S :=
  Axis.find (geometry D sph _ g six) few

theorem axis_constraint (erase : EraseLow H) (fail : ¬TaitColorable G) :
    48 + 2 * Relief.longRims H ≤ 2 * Wide.contacts H + (Axis.bad H).card := by
  apply Axis.forced (geometry D sph (unique_edges D sph g six.1) g six)
    (hinge_still D sph g six erase fail)
  exact fun disk => fail (mix_tait D sph g six erase (.inr (.inr (.inr (.inr disk)))))

theorem axis_tait (erase : EraseLow H)
    (few : 2 * Wide.contacts H + (Axis.bad H).card < 48 + 2 * Relief.longRims H) :
    TaitColorable G := by
  rcases axis_supply D sph g six few with light | plate
  · exact mix_tait D sph g six erase (.inl light)
  exact mix_tait D sph g six erase (.inr (.inr (.inr (.inr plate))))

theorem axis_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : 2 * Wide.contacts H + (Axis.bad H).card < 48 + 2 * Relief.longRims H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (axis_tait D sph g six (erase_single D sph g all) few)

end
end Sphere
end FourColor.Augment.Local.Straight
