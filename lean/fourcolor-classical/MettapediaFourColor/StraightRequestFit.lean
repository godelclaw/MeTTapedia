import MettapediaFourColor.StraightRequest

/-!
# Only the rail and back edges constrain the four switches
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

theorem compatible {m : Fin 4 → Ink} (ok : Vertex.Proper H p)
    (pair : s.Paired p) (ub : p s.u ≠ p s.b) (nz : d ≠ 0)
    (near : ¬ (Vertex.chains H p d).Reachable s.u s.v)
    (far : ¬ (Vertex.chains H p (p s.u + p s.b)).Reachable s.j s.k)
    (a : s.Allowed p d m) : Consistent H p d s.tip m := by
  let K := Vertex.chains H p d
  have uj := ok s.uj
  have way {x y : V} (l : p s.u = p x) (r : p s.j = p y) (path : K.Reachable x y) :
      d = p s.u + p s.j := by
    by_contra miss
    rw [l,r] at uj miss
    exact separated uj miss path
  have block (h : d = p s.u + p s.j) :
      K.Reachable s.u s.j ∧ K.Reachable s.v s.k := by
    have e : K.Adj s.u s.j := ⟨s.uj,h.symm⟩
    have f : K.Adj s.v s.k := ⟨s.kv.symm,by rw [h,pair.1,pair.2]⟩
    exact ⟨e.reachable,f.reachable⟩
  have uk (h : K.Reachable s.u s.k) : False :=
    near (h.trans (block (way rfl pair.2 h)).2.symm)
  have vj (h : K.Reachable s.v s.j) : False :=
    near ((block (way pair.1 rfl h)).1.trans h.symm)
  have both (h : K.Reachable s.j s.k) : m 2 = m 3 := by
    have cases := (show ∀ x y z d : Ink, x ≠ y → x ≠ z → y ≠ z → d ≠ 0 →
      d = x + z ∨ d = x + y ∨ d = y + z by decide +kernel) _ _ _ _ uj ub (ok s.jb) nz
    rcases cases with eq | eq | eq
    · exact (far (by subst d; exact h)).elim
    · exact (uk ((block eq).1.trans h)).elim
    exact a.2 eq
  have left (h : K.Reachable s.u s.j) := (a.1 (way rfl rfl h)).1
  have right (h : K.Reachable s.v s.k) := (a.1 (way pair.1 pair.2 h)).2
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (near h).elim
  · exact left h
  · exact (uk h).elim
  · exact (near h.symm).elim
  · rfl
  · exact (vj h).elim
  · exact right h
  · exact (left h.symm).symm
  · exact (vj h.symm).elim
  · rfl
  · exact both h
  · exact (uk h.symm).elim
  · exact (right h.symm).symm
  · exact (both h.symm).symm
  · rfl

end Window

end
end FourColor.Augment.Local.Straight
