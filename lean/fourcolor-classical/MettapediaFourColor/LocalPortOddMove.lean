import MettapediaFourColor.LocalPortOddStage

/-!
# Exact relocation with one side fixed

Once the two odd components are distinct, the possible new marks
are precisely all edges between them. The updated object is a
complete assignment, with a conserved edge field. This does not
assert reachability by a particular sequence of Kempe moves.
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

def across (F : SimpleGraph V) (m n : G.Dart) :=
  (F.Reachable m.fst n.fst ∧ F.Reachable m.snd n.snd) ∨
  (F.Reachable m.fst n.snd ∧ F.Reachable m.snd n.fst)

include sphere g in
theorem finish_iff (st : Stage D A a m) :
    (∃ c, whole D (paint A a c)) ↔ (traceEdges D A).Reachable m.fst m.snd :=
  (trace_iff sphere g st.fixed).trans (closed st.near)

include sphere in
theorem away_of_paint (ok : OnPart (dualGraph D) A a)
    (h : atMark D (paint A a c) m) : ¬ (traceEdges D A).Adj m.fst m.snd := by
  have e := (h m).mpr rfl
  rw [outside]
  by_cases u : A (left D m) <;> by_cases v : A (outer D m)
  · exact False.elim <| ok (link sphere m) u v (by simpa [paint,u,v] using e)
  · simp [paint,u,v] at e
  · simp [paint,u,v] at e
  exact ⟨u,v⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem different (sep : ¬ F.Reachable m.fst m.snd) (cross : across F m n) :
    ¬ F.Reachable n.fst n.snd := by
  intro path
  rcases cross with ⟨h,k⟩|⟨h,k⟩
  · exact sep ((h.trans path).trans k.symm)
  exact sep ((h.trans path.symm).trans k.symm)

include sphere g in
theorem move_iff (st : Stage D A a m)
    (sep : ¬ (traceEdges D A).Reachable m.fst m.snd) :
    (∃ c, Single G n.fst n.snd (Clock.diff (Cap.side D (paint A a c)))) ↔
      across (traceEdges D A) m n := by
  constructor
  · rintro ⟨c,h⟩
    have away := away_of_paint sphere st.fixed (single_at (m := n) h)
    exact (boundary_iff st.near sep).mp
      ((retain (m := n) sphere g st.fixed away).mp ⟨c,h⟩)
  intro cross
  have off : ¬ (traceEdges D A).Adj n.fst n.snd :=
    fun e => different sep cross e.reachable
  exact (retain (m := n) sphere g st.fixed off).mpr ((boundary_iff st.near sep).mpr cross)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
