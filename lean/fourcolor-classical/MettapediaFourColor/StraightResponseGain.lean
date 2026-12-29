import MettapediaFourColor.StraightOppositeMass
import MettapediaFourColor.LocalPortResponseClose

/-!
# Applying the four-exit law to a native obstruction

A single-edge opening is independently supplied. The specified
degree pattern is enough to complete its colouring. In the absence
of improvement, all charts must obey their response equations on
the same assignment of integer counts to the edges of the dual.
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


open ExceptionalOverlap EvenWheelBoundaryReading
open Port.Wheel

open Opposite
include g geo

theorem response_profile {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (fail : ¬∃ q, Better G r q) {h : Face D} {J Y : Fin 7 → Face D}
    (b : Triple.Rows R h J Y) (rim : RimAt R h (spokes J)) :
    Response.Profile (fun i => mass H h (J i)) := by
  let P : (Face D → Ink) → Prop := fun _ => True
  have locked : Triple.Blocked R (fun _ => True) P :=
    ⟨basic_atlas D sph uniq g geo,.all _,fun _ _ ok => fail (from_colour D sph g state ok)⟩
  have f : Triple.Turn R (fun _ => True) h J Y :=
    ⟨b,rim,at_hub D sph uniq g rim (by decide),trivial,fun _ _ => trivial⟩
  simpa only [P,count_all] using Response.profile (opposite_cuts D sph uniq g) locked f

theorem response_repair (d : (H).Dart) (deg : (H).degree d.fst = 7)
    (first : ∀ i : Fin 7, i.val < 3 → (H).degree (petal (n := 2) R d i) = 5)
    (left : Bool) (side : Response.sight H (petal (n := 2) R d)
      (Fan.before (n := 2) geo d deg) left)
    (i : Fin 7) {p : Face D → Ink} (start : Defect H d.fst (petal (n := 2) R d i) p) :
    ∃ q, Vertex.Route (erase H (Response.patch d.fst (petal (n := 2) R d)
      (Fan.before (n := 2) geo d deg) left)) p q ∧ Vertex.Proper H q := by
  have row := Triple.read_row geo d deg first
  have hub := Triple.read_order geo d deg
  exact Response.repair (basic_atlas D sph uniq g geo) (opposite_cuts D sph uniq g)
    row hub (at_hub D sph uniq g hub (by decide)) first left side i start

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U)
include all state

theorem response_gain (d : (H).Dart) (deg : (H).degree d.fst = 7)
    (first : ∀ i : Fin 7, i.val < 3 → (H).degree (petal (n := 2) R d i) = 5)
    (left : Bool) (side : Response.sight H (petal (n := 2) R d)
      (Fan.before (n := 2) geo d deg) left) : ∃ q, Better G r q := by
  obtain ⟨_,start⟩ := open_edge D sph g ((Triple.read_row geo d deg first).wheel.spoke 1) all
  obtain ⟨_,_,good⟩ := response_repair D sph uniq g geo d deg first left side 1 start
  exact from_colour D sph g state good

theorem response_chain_gain {S : Face D → Prop} {e a : (H).Dart}
    (chain : Relation.ReflTransGen (Response.Pass R S) e a) (stop : Response.Stop R S a) :
    ∃ q, Better G r q := by
  obtain ⟨_,start⟩ := open_edge D sph g e.adj all
  obtain ⟨_,_,good⟩ := Response.closes (basic_atlas D sph uniq g geo)
    (opposite_cuts D sph uniq g) chain stop start
  exact from_colour D sph g state good

end
end Sphere
end FourColor.Augment.Local.Straight
