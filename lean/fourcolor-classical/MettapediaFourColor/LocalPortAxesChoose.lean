import MettapediaFourColor.LocalPortAxesTravel
import MettapediaFourColor.LocalPortMomentStar

/-!
# Choosing one of two five-valent neighbours on a hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Axes

attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {h : W} {z z' : Fin 6 → W} {p : W → Ink}

theorem order_eq (r : RimAt R h z) (s : RimAt R h z') (at0 : z 0 = z' 0) : z = z' := by
  have step (i : Fin 6) (e : z i = z' i) : z (i+1) = z' (i+1) := by
    have t := r.order i
    rw [e] at t
    exact corner_left_unique t (s.order i)
  have a := step 0 at0
  have b := step 1 a
  have c := step 2 b
  have d := step 3 c
  have e := step 4 d
  funext k
  fin_cases k
  exacts [at0,a,b,c,d,e]

theorem fill (r : RimAt R h z) (ok : Vertex.Proper (erase G (· = h)) p)
    (miss : ¬Full (p ∘ z)) :
    ∃ c, Vertex.Proper G c ∧ ∀ i, i ≠ h → c i = p i := by
  unfold Full at miss
  push Not at miss
  obtain ⟨a,m⟩ := miss
  let c (i : W) := if i = h then a else p i
  have stay (i) (e : i ≠ h) : c i = p i := ite_eq_right e
  have fresh {i} (e : G.Adj h i) : c h ≠ c i := by
    rw [stay i e.symm.ne]
    obtain ⟨j,rfl⟩ := r.covers e
    simpa only [c,ite_true,Function.comp_apply] using (m j).symm
  refine ⟨c,?_,stay⟩
  intro i j e
  by_cases a : i = h
  · subst i; exact fresh e
  by_cases b : j = h
  · subst j; exact (fresh e.symm).symm
  rw [stay _ a,stay _ b]
  exact ok ⟨a,b,e⟩

theorem across (w : Word 6) (i : Fin 6) (a : Axis w i) : Axis w (i+3) := by
  fin_cases i <;> exact ⟨a.2.symm,a.1.symm⟩

variable [G.LocallyFinite]

/-- Rotate the rim so that the two selected axes are 0--3 and 1--4. -/
def Two (G : SimpleGraph W) [G.LocallyFinite] (z : Fin 6 → W) :=
  (G.degree (z 0) = 5 ∨ G.degree (z 3) = 5) ∧ (G.degree (z 1) = 5 ∨ G.degree (z 4) = 5)

theorem select (t : Two G z) (w : Word 6) (a : Axis w 0 ∨ Axis w 1) :
    ∃ i, G.degree (z i) = 5 ∧ Axis w i := by
  rcases a with a|a
  · rcases t.1 with f|f
    exacts [⟨0,f,a⟩,⟨3,f,across w 0 a⟩]
  rcases t.2 with f|f
  exacts [⟨1,f,a⟩,⟨4,f,across w 1 a⟩]

theorem at_six (tri : Triangular R) (row : RimAt R h z) (t : Two G z)
    (disk : Divides (erase G (· = h)) z) (ok : Vertex.Proper (erase G (· = h)) p) :
    ∃ n q, n ≤ 3 ∧ Straight.Window.Travel (erase G (· = h)) p n q ∧
      Vertex.Proper (erase G (· = h)) q ∧
      ((∃ c, Vertex.Proper G c ∧ ∀ i, i ≠ h → c i = q i) ∨
       ∃ i, G.degree (z i) = 5 ∧ Axis (q ∘ z) i) := by
  have edges : Edges (erase G (· = h)) z := fun i =>
    ⟨(row.spoke _).symm.ne,(row.spoke _).symm.ne,row.edge tri i⟩
  obtain ⟨n,q,b,steps,valid,a⟩ := three disk edges ok
  exact ⟨n,q,b,steps,valid,a.imp (fill row valid) (select t _)⟩

end Axes

end
end FourColor.Augment.Local.Port.Dual.Moment
