import MettapediaFourColor.StraightPoleSixteenGain
import MettapediaFourColor.LocalPortTandemSupply
import MettapediaFourColor.StraightAxisGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# From a single opened edge to a completed seven-star repair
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


open Port.Wheel.Parallel RimWord
variable {p t r : Face D} {v : Fin 5 → Face D}
include g geo

/-- A single field opening at the centre suffices for the exchange. -/
theorem tandem_route (z : Fin 17 → Face D) (chart : Plate.Chart Tandem.frame R z)
    (q : Face D → Ink) {y : Face D} (field : Defect H (z 0) y q) :
    ∃ f, Vertex.Route (Tandem.frame.chartGraph H z) q f ∧ Vertex.Proper H f := by
  apply Tandem.repair geo chart
    (plate_divides D sph uniq g geo chart Tandem.room Tandem.connected)
  intro x w e a b eq
  rcases field.2 e eq with h|h
  · exact a h.1
  exact b h.2

theorem tandem_colour (pent : (H).degree p = 5) (row : RimAt R p v)
    (da : (H).degree (v 0) = 6) (db : (H).degree (v 1) = 6)
    (dc : (H).degree (v 2) = 6) (dd : (H).degree (v 3) = 6)
    (dt : (H).degree t = 5) (nt : p ≠ t) (ha : (H).Adj (v 0) t) (hb : (H).Adj (v 1) t)
    (dr : (H).degree r = 5) (nr : p ≠ r) (hc : (H).Adj (v 2) r) (hd : (H).Adj (v 3) r)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : TaitColorable G := by
  obtain ⟨z,chart,h⟩ := Tandem.supply geo pent row da db dc dd dt nt ha hb dr nr hc hd
  obtain ⟨q,field⟩ := open_edge D sph g (row.spoke 0) all
  rw [← h] at field
  obtain ⟨f,_,good⟩ := tandem_route D sph uniq g geo z chart q field
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g good

end
end Sphere
end FourColor.Augment.Local.Straight
