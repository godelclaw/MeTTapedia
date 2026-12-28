import MettapediaFourColor.StraightPoleThreeEntries
import MettapediaFourColor.LocalPortOverlapClasses

/-!
# Geometric parity obstructions required in the residual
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

include g

variable {r : V → F2} {U : Finset V}

theorem gain_window (state : Narrow G r U) (h : Entries H x y p)
    (nz : ∀ i, d i ≠ 0) {b : Fin 3 → Face D → F2}
    (steps : ReachThree D sph x y (fun i => Batch.cut (d i) (p i)) b)
    (ok : Chamber.SideBit.Junction.EvenParts (Overlap.Window D sph x y b)) :
    ∃ q, Better G r q := by
  obtain ⟨q,good,_⟩ :=
    (Overlap.classes g (fun i => on_spoke (h i).2) nz).mpr ⟨b,steps,ok⟩
  exact from_colour D sph g state good

theorem gain_mark (state : Narrow G r U) {a b : V} {q : Face D → Ink}
    (hp : Vertex.Proper (exterior D a b) q) (u : e ≠ 0) {c : Face D → F2}
    (steps : Relation.ReflTransGen (Meet D (exterior D a b)) (Batch.cut e q) c)
    (ok : Even (part (Overlap.available D H c) a).card ∨ (Overlap.available D H c).Reachable a b) :
    ∃ t, Better G r t := by
  obtain ⟨_,_,h⟩ := Overlap.escape g hp u steps ok
  exact from_colour D sph g state h

/-- Only geometric hypotheses supply the initial fields.
The parity obstructions then follow if the state cannot improve. -/
def LockedMarks :=
  ∀ m : G.Dart, ∃ q, Vertex.Proper (exterior D m.fst m.snd) q ∧
    q (left D m) = q (outer D m) ∧
    ∀ e, e ≠ 0 → ∀ c, Relation.ReflTransGen (Meet D (exterior D m.fst m.snd))
      (Batch.cut e q) c → Overlap.Apart (Overlap.available D H c) m.fst m.snd

def LockedTriples :=
  ∀ x : Face D, (∃ y p, Entries H x y p) ∧
    ∀ y p, Entries H x y p → ∀ d : Fin 3 → Ink, (∀ i, d i ≠ 0) →
      ∀ b, ReachThree D sph x y (fun i => Batch.cut (d i) (p i)) b →
        ∃ S : Finset V, ¬Even S.card ∧ Overlap.Sealed (Overlap.Window D sph x y b) S

theorem mark_locks (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (fail : ¬TaitColorable G) :
    LockedMarks D sph := by
  intro m
  obtain ⟨q,ok,t⟩ := Overlap.actual g D sph all m
  refine ⟨q,ok,t,fun e u => (Overlap.obstruction g ok u).mp ?_⟩
  rintro ⟨w,_,good⟩
  exact fail (ReadsGraph.colour (D := D) sph (fun _ _ => Iff.rfl) g good)

include geo in
theorem triple_locks (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (fail : ¬TaitColorable G) :
    LockedTriples D sph := by
  intro z
  refine ⟨supply_three D sph uniq g geo all z,fun ys fields h ds u =>
    (Overlap.obstruction_three g (fun i => on_spoke (h i).2) u).mp ?_⟩
  rintro ⟨w,good,_⟩
  exact fail (ReadsGraph.colour (D := D) sph (fun _ _ => Iff.rfl) g good)

end
end Sphere
end FourColor.Augment.Local.Straight
