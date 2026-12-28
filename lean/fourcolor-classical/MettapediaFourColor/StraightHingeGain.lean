import MettapediaFourColor.StraightPentagonResidual
import MettapediaFourColor.StraightPoleHingeBranches

/-!
# Colouring from the localized shortage

Every chart is instantiated on the same sphere. For the directional
chart the colour field first enters through the pentagon in the
middle. The resulting route may change colours outside the chart.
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

include g geo in
theorem hinge_opening (erase : EraseLow H) (op : Hinge.Opening R) : TaitColorable G := by
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  rcases op with ⟨h, ⟨z, chart, _⟩ | ⟨z, chart, _⟩ | hit | hit | ⟨z, chart, _⟩⟩
  · obtain ⟨_, _, _, _, proper⟩ := ForwardTips.repair geo chart
      (plate_divides D sph uniq g geo chart ForwardTips.room ForwardTips.connected) erase
    exact read.colour sph g proper
  · have disk := plate_divides D sph uniq g geo (chart.backwards ForwardTips.mirrors)
      ForwardTips.backRoom ForwardTips.backConnected
    obtain ⟨_, _, _, _, proper⟩ :=
      ForwardTips.repair (Plate.reflect_geo geo) chart (Plate.back_disk disk) erase
    exact read.colour sph g proper
  · exact tips_tait D sph uniq g geo erase (h := h) (.inl hit)
  · exact junction_tait D sph uniq g geo erase (h := h) (.inl (.inl hit))
  obtain ⟨_, field⟩ := exterior_at chart erase (0 : Fin 7) (1 : Fin 7)
    (by decide) (by decide) ⟨⟨0, by decide⟩, rfl⟩
  obtain ⟨_, _, proper⟩ := Tripod.repair geo chart
    (plate_divides D sph uniq g geo chart Tripod.room Tripod.connected) field
  exact read.colour sph g proper

variable (six : CubicDualInternallySixConnected G)
local notation "A" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

include g six

theorem hinge_still (erase : EraseLow H) (fail : ¬TaitColorable G) : Hinge.Still A :=
  ⟨quiet_of_erase D sph g six erase fail,
    fun op => fail (hinge_opening D sph _ g (geometry D sph _ g six) erase op),
    guards_of_erase D sph g six erase fail⟩

theorem hinge_balance (erase : EraseLow H) (fail : ¬TaitColorable G) :
    120 + Hinge.margin H ≤ Hinge.shortage H ∧
    Hinge.shortage H ≤ Hinge.outside H + 6 * (Hinge.centres H).card := by
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have s := hinge_still D sph g six erase fail
  have b : Hinge.shortage H ≤ Hinge.outside H + 2 * (Hinge.covered H).card :=
    Hinge.upper_shortage ok s.guards
  have a : (Hinge.covered H).card ≤ 3 * (Hinge.centres H).card := Hinge.covered_card ok s.guards
  exact ⟨Hinge.euler ok s, by omega⟩

theorem hinge_tait (erase : EraseLow H)
    (few : min (Hinge.shortage H) (Hinge.outside H + 6 * (Hinge.centres H).card) <
      120 + Hinge.margin H) : TaitColorable G := by
  by_contra fail
  obtain ⟨a, b⟩ := hinge_balance D sph g six erase fail
  omega

theorem nineteen_tait (erase : EraseLow H)
    (clean : ∀ p, (H).degree p = 5 → LeafPay.Clean H p)
    (few : (Hinge.centres H).card ≤ 19) : TaitColorable G := by
  by_contra fail
  have ok := geometry D sph (unique_edges D sph g six.1) g six
  have : 20 ≤ (Hinge.centres H).card :=
    Hinge.twenty ok (hinge_still D sph g six erase fail) clean
  omega

theorem hinge_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (few : min (Hinge.shortage H) (Hinge.outside H + 6 * (Hinge.centres H).card) <
      120 + Hinge.margin H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (hinge_tait D sph g six (erase_single D sph g all) few)

theorem nineteen_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (clean : ∀ p, (H).degree p = 5 → LeafPay.Clean H p)
    (few : (Hinge.centres H).card ≤ 19) :
    ∃ q, Better G r q :=
  gain_of_tait g state (nineteen_tait D sph g six (erase_single D sph g all) clean few)

end
end Sphere
end FourColor.Augment.Local.Straight
