import MettapediaFourColor.LocalPortOddBoundary

/-!
# Reconstruct the one-zero flow at exactly the selected edge

Keep the first two-colour assignment on its entire domain.
The second assignment may change on any number of faces.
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


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

def atMark (D : Data G) (p : Face D → Ink) (m : G.Dart) :=
  ∀ n : G.Dart, p (left D n) = p (outer D n) ↔ n.edge = m.edge

theorem single_at :
    Single G m.fst m.snd (Clock.diff (Cap.side D p)) → atMark D p m := by
  intro s n
  have e := s.zero _ _ n.adj
  change Clock.diff (Cap.side D p) n.edge = 0 ↔ n.edge = m.edge at e
  rw [Dual.diff_at,ink_zero] at e
  exact e

include sphere g in
theorem field_at (h : atMark D p m) :
    Single G m.fst m.snd (Clock.diff (Cap.side D p)) := by
  refine ⟨m.adj,?_,Dual.conservation D sphere g p⟩
  intro i j e
  let n : G.Dart := ⟨(i,j),e⟩
  rw [show s(i,j) = n.edge from rfl,Dual.diff_at,ink_zero]
  exact h n

include sphere in
theorem paint_at (ok : OnPart (dualGraph D) A a)
    (miss : ¬ (traceEdges D A).Adj m.fst m.snd) :
    atMark D (paint A a c) m ↔ brokenBit D A m c := by
  constructor
  · intro h n u v
    simpa [paint,u,v] using h n
  intro h n
  by_cases off : ¬ (traceEdges D A).Adj n.fst n.snd
  · obtain ⟨u,v⟩ := (outside n).mp off
    simpa [paint,u,v] using h n u v
  have neq : n.edge ≠ m.edge := by
    intro e
    rcases (dart_edge_eq_iff n m).mp e with rfl|rfl
    · exact off miss
    exact off fun t => miss t.symm
  rw [iff_false_intro neq,iff_false]
  by_cases u : A (left D n) <;> by_cases v : A (outer D n)
  · simpa [paint,u,v] using ok (link sphere n) u v
  · simp [paint,u,v]
  · simp [paint,u,v]
  exact False.elim (off ((outside n).mpr ⟨u,v⟩))

include sphere g in
theorem retain (ok : OnPart (dualGraph D) A a)
    (miss : ¬ (traceEdges D A).Adj m.fst m.snd) :
    (∃ c, Single G m.fst m.snd (Clock.diff (Cap.side D (paint A a c)))) ↔
      Near (traceEdges D A) m.fst m.snd := by
  rw [near_iff sphere g]
  apply exists_congr
  intro c
  rw [← paint_at sphere ok miss]
  exact ⟨single_at,field_at sphere g⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
