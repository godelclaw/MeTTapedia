import MettapediaFourColor.LocalPortJunctionShortfall
import MettapediaFourColor.StraightJunctionResidual

/-!
# Restoring pentagon neighbourhoods with one complete field

Pass from the combinatorial opportunity to a drawing of its
boundary on the same sphere. In the reflected case the disk and
the exterior assignment are transported together.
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

include g geo in
theorem tips_tait (erase : EraseLow H) {h : Face D} (hit : Junction.Pattern R h) :
    TaitColorable G := by
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  rcases hit with ⟨z, chart, _⟩ | ⟨z, chart, _⟩ | ⟨z, chart, _⟩
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 8) (1 : Fin 8)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    obtain ⟨_, _, proper⟩ := OuterTips.repair geo chart
      (plate_divides D sph uniq g geo chart OuterTips.room OuterTips.connected) field
    exact read.colour sph g proper
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 10) (1 : Fin 10)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    obtain ⟨_, _, proper⟩ := InnerTips.repair geo chart
      (plate_divides D sph uniq g geo chart InnerTips.room InnerTips.connected) field
    exact read.colour sph g proper
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 10) (1 : Fin 10)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    have disk := plate_divides D sph uniq g geo (chart.backwards InnerTips.mirrors)
      InnerTips.backRoom InnerTips.backConnected
    obtain ⟨_, _, proper⟩ := InnerTips.repair (Plate.reflect_geo geo) chart
      (Plate.back_disk disk) field
    exact read.colour sph g proper

variable (six : CubicDualInternallySixConnected G)
local notation "A" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

include g six

theorem opportunity_tait (erase : EraseLow H) (op : Junction.Opportunity A) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  rcases op with hit | ⟨_, t | t⟩
  · exact wings_of_erase D sph g six erase hit
  · exact tips_tait D sph shared g ok erase t
  exact junction_tait D sph shared g ok erase (Or.inr t)

theorem pentagon_shortfall (erase : EraseLow H) (fail : ¬TaitColorable G) :
    36 + 2 * (∑ h ∈ LargeFaces H, ((H).degree h - 9)) ≤ 3 * (Junction.outstanding A).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact outstanding_bound ok (direction_balance D sph g six)
    fun op => fail (opportunity_tait D sph g six erase op)

theorem pentagon_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : 3 * (Junction.outstanding A).card <
      36 + 2 * (∑ h ∈ LargeFaces H, ((H).degree h - 9))) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  exact few.not_ge (pentagon_shortfall D sph g six (erase_single D sph g all) fail)

end
end Sphere
end FourColor.Augment.Local.Straight
