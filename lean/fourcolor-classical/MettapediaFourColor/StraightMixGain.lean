import MettapediaFourColor.StraightReliefResidual
import MettapediaFourColor.StraightBranchMixSelection

/-!
# A single pentagon touching both sizes of high neighbour

Charge each pentagon at most once for this condition, independently of
the number and degrees of its large neighbours.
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

theorem mix_supply (few : Wide.contacts H + (Mix.junctions H).card < 20) :
    Mix.Opportunity (geometry D sph (unique_edges D sph g six.1) g six) :=
  Mix.supply _ few

theorem mix_tait (erase : EraseLow H)
    (win : Mix.Opportunity (geometry D sph (unique_edges D sph g six.1) g six)) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  rcases win with earlier|small|front|back|disk
  · by_contra fail
    exact earlier (hinge_still D sph g six erase fail)
  · exact small_move_tait D sph shared g ok (low_wheels (actual D sph shared g ok) erase) small
  · exact branch_opening D sph shared g ok erase (.inl front)
  · exact branch_opening D sph shared g ok erase (.inr back)
  exact contract_tait D sph shared g ok erase disk

theorem mix_constraints (erase : EraseLow H) (fail : ¬TaitColorable G) :
    120 + 5 * Relief.longRims H ≤ 6 * Wide.contacts H + Mix.loss H ∧
    120 + 5 * Relief.longRims H ≤ 6 * Mix.contacts H ∧
    20 ≤ Wide.contacts H + (Mix.junctions H).card := by
  have off : ¬ Mix.Opportunity (geometry D sph (unique_edges D sph g six.1) g six) :=
    fun win => fail (mix_tait D sph g six erase win)
  have bound : 120 + 5 * Relief.longRims H ≤ 6 * Wide.contacts H + Mix.loss H :=
    (Mix.selection _).resolve_left off
  have cap : Mix.loss H ≤ 6 * (Mix.marks H).card :=
    Mix.cap (geometry D sph _ g six) (hinge_still D sph g six erase fail).guards
  have up := Mix.upper (G := H)
  unfold Mix.contacts at up ⊢
  omega

theorem mix_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : Wide.contacts H + (Mix.junctions H).card < 20) :
    ∃ q, Better G r q :=
  gain_of_tait g state (mix_tait D sph g six (erase_single D sph g all)
    (mix_supply D sph g six few))

end
end Sphere
end FourColor.Augment.Local.Straight
