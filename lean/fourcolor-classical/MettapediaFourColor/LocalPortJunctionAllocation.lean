import MettapediaFourColor.LocalPortJunctionCounts

/-!
# Two disjoint groups of faces suffice

A trace with even components can be enlarged freely. Two disjoint
groups with that property therefore admit every allocation of the
other faces. The two bits are then reconstructed independently on
opposite sides of the very same allocation.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}

variable {B T : Face D → Prop}

theorem grown (h : ∀ i, A i → B i) : traceEdges D A ≤ traceEdges D B := by
  rintro i j ⟨e,z⟩
  exact ⟨e,z.imp (h _) (h _)⟩

include g in
theorem preserve (h : ∀ i, A i → B i) (ea : EvenParts (traceEdges D A)) :
    EvenParts (traceEdges D B) := by
  obtain ⟨f,b,t⟩ := Phase.route g (sub D A) ((counts _).mpr ea)
  exact (counts _).mp (Phase.balance g b fun _ _ n => t fun e => n (grown h e))

include sphere g in
theorem partner :
    (∃ a, OnPart (dualGraph D) A a) ↔ EvenParts (traceEdges D (fun i => ¬ A i)) := by
  rw [← counts,← primal sphere g]
  constructor
  · rintro ⟨a,p⟩
    exact ⟨a,fun _ _ h => p h.1 (not_not.mp h.2.1) (not_not.mp h.2.2)⟩
  rintro ⟨a,p⟩
  exact ⟨a,fun _ _ h u v => p ⟨h,not_not.mpr u,not_not.mpr v⟩⟩

include sphere g in
theorem allocation :
    (∃ a c, whole D (paint A a c)) ↔
      EvenParts (traceEdges D A) ∧ EvenParts (traceEdges D (fun i => ¬A i)) := by
  constructor
  · rintro ⟨a,c,h⟩
    have ok : OnPart (dualGraph D) A a := by
      intro i j e u v eq
      exact SideBit.proper h e (by simp [paint,u,v,eq])
    exact ⟨(trace_iff sphere g ok).mp ⟨c,h⟩,(partner sphere g).mp ⟨a,ok⟩⟩
  rintro ⟨ea,eb⟩
  obtain ⟨a,ok⟩ := (partner sphere g).mpr eb
  exact ⟨a,(trace_iff sphere g ok).mpr ea⟩

include sphere g in
theorem flexible (ea : EvenParts (traceEdges D A)) (eb : EvenParts (traceEdges D B))
    (l : ∀ i, A i → T i) (r : ∀ i, B i → ¬T i) :
    ∃ a c, whole D (paint T a c) :=
  (allocation sphere g).mpr ⟨preserve g l ea,preserve g r eb⟩

include sphere g in
theorem progress (ea : EvenParts (traceEdges D A)) (eb : EvenParts (traceEdges D B))
    (sep : ∀ i, B i → ¬ A i) (state : Narrow G r W) : ∃ r', Better G r r' := by
  obtain ⟨_,_,p⟩ := flexible sphere g ea eb (fun _ => id) sep
  exact gain_of_tait g state (Chamber.colour sphere g p)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
