import MettapediaFourColor.LocalPortJunctionBalance
import MettapediaFourColor.LocalPortPlateDivide
import MettapediaFourColor.StraightOppositeMass

/-!
# A junction supplies a complete repair

Each chart contains an edge from a high vertex to a pentagon.
Erase just that pentagon, then forget the rest of the interior.
Planarity supplies the disk condition for the actual exterior.
The filling theorem retains one field during all its exchanges.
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

theorem exterior_at {W : Type} {K : SimpleGraph W} [K.LocallyFinite] {S : Data K}
    {P : Plate} {z : P.Label → W} (chart : P.Chart S z) (erase : EraseLow K)
    (c j : P.Cell) (high : 7 ≤ P.count c) (low : P.count j ≤ 6)
    (link : P.AtCell c (P.base j)) : ∃ q, Vertex.Proper (P.chartGraph K z) q := by
  obtain ⟨q, field⟩ := erase (high.trans_eq (chart.size c).symm)
    (chart.adj link) ((chart.size j).trans_le low)
  exact ⟨q,fun _ _ l => field l.2.2 (fun t => l.1 ⟨j,t.symm⟩) (fun t => l.2.1 ⟨j,t.symm⟩)⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

include g geo in
theorem junction_tait (erase : EraseLow H) {h : Face D} (hit : Junction.Opening R h) :
    TaitColorable G := by
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  rcases hit with (⟨z, chart, _⟩ | ⟨z, chart, _⟩) | ⟨z, chart, _⟩ | ⟨z, chart, _⟩
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 9) (1 : Fin 9)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    obtain ⟨_, _, proper⟩ := Fork.repair geo chart
      (plate_divides D sph uniq g geo chart Fork.room Fork.connected) field
    exact read.colour sph g proper
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 10) (1 : Fin 10)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    obtain ⟨_, _, proper⟩ := Arch.repair geo chart
      (plate_divides D sph uniq g geo chart Arch.room Arch.connected) field
    exact read.colour sph g proper
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 10) (1 : Fin 10)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    obtain ⟨_, _, proper⟩ := Octagon.repair geo chart
      (plate_divides D sph uniq g geo chart Octagon.room Octagon.connected) field
    exact read.colour sph g proper
  · obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 10) (1 : Fin 10)
      (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
    have disk := plate_divides D sph uniq g geo (chart.backwards Octagon.mirrors)
      Octagon.backRoom Octagon.backConnected
    obtain ⟨_, _, proper⟩ := Octagon.repair (Plate.reflect_geo geo) chart
      (Plate.back_disk disk) field
    exact read.colour sph g proper

variable (six : CubicDualInternallySixConnected G)
local notation "A" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

include g six

theorem few_other_tait (erase : EraseLow H) (few : (Junction.other A).card < 12) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨_, hit⟩ := Junction.supply ok (direction_balance D sph g six) few
  exact junction_tait D sph shared g ok erase hit

theorem few_other_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (few : (Junction.other A).card < 12) :
    ∃ q, Better G r q :=
  gain_of_tait g state (few_other_tait D sph g six (erase_single D sph g all) few)

theorem junction_bound (erase : EraseLow H) (fail : ¬TaitColorable G) :
    48 + Junction.spare A + Junction.excess A ≤ 4 * (Junction.other A).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact Junction.necessary ok (direction_balance D sph g six)
    fun _ hit => fail (junction_tait D sph shared g ok erase hit)

theorem junction_degree (erase : EraseLow H) (fail : ¬TaitColorable G) :
    36 + 2 * (∑ h ∈ LargeFaces H, ((H).degree h - 9)) ≤ 3 * (Junction.other A).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact Junction.degree_bound ok (direction_balance D sph g six)
    fun _ hit => fail (junction_tait D sph shared g ok erase hit)

theorem junction_degree_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : 3 * (Junction.other A).card < 36 + 2 * (∑ h ∈ LargeFaces H, ((H).degree h - 9))) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  exact few.not_ge (junction_degree D sph g six (erase_single D sph g all) fail)

end
end Sphere
end FourColor.Augment.Local.Straight
