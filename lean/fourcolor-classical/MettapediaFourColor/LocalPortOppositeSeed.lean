import MettapediaFourColor.LocalPortMeshPlay

/-!
# Propagate a face choice across opposite tips

In the dual, two triangles sharing an edge have the same two
base vertices. Identify their third vertices. The number of
selected faces at a cubic vertex is constant if selection
respects all these identifications.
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

namespace Opposite

def Coherent (D : Data G) (A : Face D → Prop) :=
  ∀ l : G.Dart, A (tipAt D l) ↔ A (tipAt D l.symm)

def uniqueOf (p q r : Prop) :=
  (p ∧ ¬q ∧ ¬r) ∨ (¬p ∧ q ∧ ¬r) ∨ (¬p ∧ ¬q ∧ r)

def one (D : Data G) (A : Face D → Prop) (l : G.Dart) :=
  uniqueOf (A (left D l)) (A (outer D l)) (A (tipAt D l))

def Cover (D : Data G) (A : Face D → Prop) := ∀ l : G.Dart, one D A l

theorem reverse (h : Coherent D A) (e : one D A m) : one D A m.symm := by
  change uniqueOf (A (outer D m)) (A (left D m)) (A (tipAt D m.symm))
  rw [← h m]
  unfold one at e
  unfold uniqueOf at e ⊢
  tauto

include sphere g in
theorem turn_back (e : one D A m) : one D A (advance D m).symm := by
  change uniqueOf (A (tipAt D m)) (A (left D (advance D m)))
    (A (outer D (advance D (advance D m).symm)))
  rw [advance_left,preceding sphere g m]
  unfold one at e
  unfold uniqueOf at e ⊢
  tauto

include sphere g in
theorem round_vertex (a : one D A m) (e : m.snd = n.snd) : one D A n := by
  have r := around_rho D sphere g
  have b := m.adj.symm
  have c := r.three g b
  have d : G.Adj m.snd n.fst := e.symm ▸ n.adj.symm
  have next := turn_back sphere g a
  rcases list_three g b (r.near b) (r.near (r.near b)) (r.away b).symm c.1.symm
    c.2.1.symm _ d with h|h|h
  · rw [← SimpleGraph.Dart.ext m n (Prod.ext h.symm e)]
    exact a
  · have eq : n = (advance D m).symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (h.trans (Dual.ends m).2.symm)
        (e.symm.trans (Dual.ends m).1.symm))
    exact eq.symm ▸ next
  have eq : n = (advance D (advance D m).symm).symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · change n.fst = (advance D (advance D m).symm).snd
      rw [(Dual.ends _).2]
      change _ = around D (advance D m).fst (advance D m).snd
      rw [(Dual.ends m).1,(Dual.ends m).2]
      exact h
    · exact e.symm.trans ((Dual.ends (D := D) m).1.symm.trans
        (Dual.ends (D := D) (advance D m).symm).1.symm)
  rw [eq]
  exact turn_back sphere g next

include sphere g in
theorem propagate (h : Coherent D A) (a : one D A m) : Cover D A := by
  have step (i : V) (w : G.Reachable m.snd i) :
      ∀ n : G.Dart, n.snd = i → one D A n := by
    rw [reachable_iff_reflTransGen] at w
    induction w with
    | refl => exact fun n e => round_vertex sphere g a e.symm
    | @tail x y _ e ih =>
      let n : G.Dart := ⟨(x,y),e⟩
      have k := reverse h (ih n.symm rfl)
      exact fun _ d => round_vertex sphere g (m := n) k d.symm
  exact fun n => step _ (g.conn _ _) n rfl

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
