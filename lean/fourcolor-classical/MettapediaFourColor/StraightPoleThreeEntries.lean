import MettapediaFourColor.StraightPoleContourGain
import MettapediaFourColor.LocalPortOverlapEscape

/-!
# Source the three openings without choosing their common cut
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

open Surround Port.Wheel Surround.EndCount

open Chamber.Layer Chamber.Layer.Batch Port.Dual.Overlap

variable {x : Face D} {y : Fin 3 ↪ Face D} {p : Fin 3 → Face D → Ink}
  {d : Fin 3 → Ink} {e : Ink}

def Entries {W : Type} (J : SimpleGraph W) (x : W) (y : Fin 3 ↪ W)
    (p : Fin 3 → W → Ink) :=
  ∀ i, J.Adj x (y i) ∧ Defect J x (y i) (p i)

include g in
theorem open_three (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (adj : ∀ i, (H).Adj x (y i)) : ∃ p, Entries H x y p := by
  choose p hp using fun i => open_edge D sph g (adj i) all
  exact ⟨p,fun i => ⟨adj i,hp i⟩⟩

include g geo in
theorem supply_three (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (x : Face D) : ∃ y p, Entries H x y p := by
  have enough : Fintype.card (Fin 3) ≤ Fintype.card ((H).neighborSet x) := by
    rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree]
    exact le_trans (by decide : 3 ≤ 5) (geo.minimum_degree x)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le enough
  let y : Fin 3 ↪ Face D := ⟨fun i => (a i).val,fun _ _ h => a.injective (Subtype.ext h)⟩
  exact ⟨y,open_three D sph g (y := y) all (fun i => (a i).property)⟩

include g in
theorem window_routes (h : Entries H x y p) (nz : ∀ i, d i ≠ 0) (v : e ≠ 0)
    (ne : ∀ i, d i ≠ e)
    (ok : Chamber.SideBit.Junction.EvenParts
      (Overlap.Window D sph x y (fun i => Batch.cut (d i) (p i)))) :
    ∃ q, Vertex.Proper H q ∧ ∀ i, Vertex.Route (Spoke H x (y i)) (p i) q := by
  obtain ⟨q,r,t⟩ := (Overlap.restore g (fun i => on_spoke (h i).2) nz v ne).mp ok
  refine ⟨q,r,fun i => ?_⟩
  obtain ⟨_,u,w⟩ := t i
  exact u.route.trans w.route

end
end Sphere
end FourColor.Augment.Local.Straight
