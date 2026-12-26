import MettapediaFourColor.LocalPortOddExchange

/-!
# An edge on the common boundary cuts every return

In the two-colour graph on the opened dual, an additional
edge separates the ends of the old mark precisely when it
connects the two odd trace components on the primal side.
No choice of a particular return path enters the criterion.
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

def cutsReturn (D : Data G) (p : Face D → Ink) (m n : G.Dart) :=
  ¬ (Vertex.chains (gap D m n) p stepBit).Reachable (left D m) (outer D m)

include sphere g in
theorem cuts_of_across (st : Stage D A a m)
    (sep : ¬ (traceEdges D A).Reachable m.fst m.snd)
    (p0 : atMark D (paint A a c) m) (ne : m.edge ≠ n.edge)
    (path : across (traceEdges D A) m n) :
    cutsReturn D (paint A a c) m n := by
  obtain ⟨b,h⟩ := (move_iff sphere g st sep).mpr path
  have pm := single_at (m := n) h
  exact apart (gaps' pm m) (fun u => by simp [paint]; split <;> rfl)
    ((p0 m).mpr rfl) (fun e => ne ((pm m).mp e))

theorem mark_or_whole (d : ∀ t : G.Dart, t.edge ≠ n.edge →
    p (left D t) ≠ p (outer D t)) : atMark D p n ∨ whole D p := by
  by_cases e : p (left D n) = p (outer D n)
  · left
    intro t
    refine ⟨fun h => Classical.byContradiction fun ne => d t ne h,fun eq => ?_⟩
    rcases (dart_edge_eq_iff t n).mp eq with rfl|rfl
    · exact e
    exact e.symm
  right
  intro t
  by_cases eq : t.edge = n.edge
  · exact same_edge e eq
  exact d t eq

include sphere g in
theorem on_cut (st : Stage D A a m)
    (sep : ¬ (traceEdges D A).Reachable m.fst m.snd)
    (p0 : atMark D (paint A a c) m) (cut : cutsReturn D (paint A a c) m n) :
    ∃ c', exchange D m n (paint A a c) = paint A a c' ∧
      atMark D (paint A a c') n := by
  obtain ⟨c',e⟩ := keeps_first (n := n) (a := a) (c := c) ((outside m).mp st.away).1
  refine ⟨c',e,?_⟩
  apply Or.resolve_right (mark_or_whole ?_) (fun h => sep ((finish_iff sphere g st).mp ⟨_,h⟩))
  intro t nt
  rw [← e]
  by_cases mt : t.edge = m.edge
  · exact same_edge (split_at ((p0 m).mpr rfl) cut) mt
  exact after sphere p0 t mt nt

include sphere g in
theorem cut_iff (st : Stage D A a m)
    (sep : ¬ (traceEdges D A).Reachable m.fst m.snd)
    (p0 : atMark D (paint A a c) m) (ne : m.edge ≠ n.edge) :
    cutsReturn D (paint A a c) m n ↔ across (traceEdges D A) m n := by
  refine ⟨fun cut => ?_,cuts_of_across sphere g st sep p0 ne⟩
  obtain ⟨_,_,p⟩ := on_cut sphere g st sep p0 cut
  exact (move_iff sphere g st sep).mp ⟨_,field_at sphere g p⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
