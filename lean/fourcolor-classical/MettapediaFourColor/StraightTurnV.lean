import MettapediaFourColor.StraightReleaseW

/-!
# One final exchange at the nearer tip, in two different windows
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

variable {c : Names}
open Names

/-- The same move at v either finishes or closes the two pairs in
reverse orientation. The colour at z decides whether it moves too. -/
theorem turn_v {i l : Fin 4} (r : s.Row p c 0 2 i 0 2 l 3) (a : i ≠ 0) (b : i ≠ 2)
    (z : l = 0 ∨ l = 1) (away : ¬(Vertex.chains H p (c 0+c 2)).Reachable s.u s.v) :
    s.Row (Vertex.flip H p (c 0+c 2) s.v) c 0 2 i 2 0 (if l = 0 then 2 else 1) 3 := by
  let d := c 0+c 2
  let K := Vertex.chains H p d
  have vu : ¬K.Reachable s.v s.u := fun h => away h.symm
  have uj : K.Adj s.u s.j := ⟨s.uj, by rw [r.left,r.front]⟩
  have kv : K.Adj s.k s.v := ⟨s.kv, by rw [r.next,r.right]⟩
  have vj : ¬K.Reachable s.v s.j := fun h => vu (h.trans uj.symm.reachable)
  have vk := kv.symm.reachable
  have move (t : V) (x : p t = c 0) (y : K.Reachable s.v t) :
      Vertex.flip H p (c 0+c 2) s.v t = c 2 := by
    unfold K d at y
    simp [Vertex.flip,y,x,←add_assoc]
  have no (t : V) (x : ¬K.Reachable s.v t) : Vertex.flip H p (c 0+c 2) s.v t = p t := by
    unfold K d at x
    simp [Vertex.flip,x]
  refine ⟨(no _ vu).trans r.left,(no _ vj).trans r.front,?_,move _ r.next vk,
    ?_,?_,?_⟩
  · rw [add_comm]
    exact off r.right r.back b a
  · rw [add_comm]
    exact vertex r.right 0
  · rcases z with rfl|rfl
    · exact move _ r.base (show K.Adj s.v s.z from
        ⟨s.vz,by rw [r.right,r.base,add_comm]⟩).reachable
    rw [add_comm]
    exact off r.right r.base (by decide) (by decide)
  rw [add_comm]
  exact off r.right r.top (by decide) (by decide)

theorem lift_v (r : s.Row p c 0 2 1 0 2 1 3)
    (away : ¬(Vertex.chains H p (c 0+c 2)).Reachable s.u s.v) :
    s.Fill (Vertex.flip H p (c 0+c 2) s.v) := by
  have w : s.Row (Vertex.flip H p (c 0+c 2) s.v) c 0 2 1 2 0 1 3 :=
    turn_v r (by decide) (by decide) (.inr rfl) away
  refine ⟨c 2,c 3,?_⟩
  simp only [Fit,w.left,w.front,w.back,w.next,w.right,w.base,w.top]
  repeat' first | constructor | exact diff c (by decide)

end Window

end
end FourColor.Augment.Local.Straight
