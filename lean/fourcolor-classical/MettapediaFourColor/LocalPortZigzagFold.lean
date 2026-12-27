import MettapediaFourColor.LocalPortZigzagFront

/-!
# Cubicity prevents folding within a front
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k n j : ℕ} {p : Profile G k n}

namespace Front
variable (f : Front p j)

theorem level (i) : p.h (f.l i) = 2*j + 1 := (f.lower _).mpr ⟨i,rfl⟩

theorem up (i) : ∃ v, G.Adj (f.r i) v ∧ p.h v = 2*j + 3 := by
  have := f.live
  obtain ⟨v,e,u⟩ := p.next (f.r i) (by rw [f.upper]; omega) (by rw [f.upper]; omega)
  exact ⟨v,e,by rw [← u,f.upper]⟩

theorem down (i) : ∃ v, G.Adj (f.l i) v ∧ p.h v = 2*j := by
  have := f.live
  obtain ⟨v,e,u⟩ := p.prev (f.l i) (by rw [f.level]; omega) (by rw [f.level]; omega)
  rw [f.level] at u
  exact ⟨v,e,by omega⟩

def ahead (i) := (f.up i).choose
def behind (i) := (f.down i).choose

theorem lead (i) : G.Adj (f.r i) (f.ahead i) := (f.up i).choose_spec.1
theorem trail (i) : G.Adj (f.l i) (f.behind i) := (f.down i).choose_spec.1
theorem next_h (i) : p.h (f.ahead i) = 2*j + 3 := (f.up i).choose_spec.2
theorem prev_h (i) : p.h (f.behind i) = 2*j := (f.down i).choose_spec.2

variable [DecidableRel G.Adj]

theorem upper_list (g : Geometry G) (i) (v) (e : G.Adj (f.r i) v) :
    v = f.l i ∨ v = f.l (finRotate k i) ∨ v = f.ahead i := by
  have diff (z) : f.l z ≠ f.ahead i := by
    intro q
    have := congrArg p.h q
    rw [f.level,f.next_h] at this
    omega
  exact list_three g (f.join i).symm (f.bend i).symm (f.lead i)
    (fun q => next_ne (by have := p.width; omega) i (f.unique q.symm))
    (diff _) (diff _) v e

theorem inject (g : Geometry G) : Function.Injective f.r := by
  have endpt (x i) (h : G.Adj (f.l x) (f.r i)) : x = i ∨ x = finRotate k i := by
    rcases f.upper_list g i _ h.symm with e|e|e
    · exact .inl (f.unique e)
    · exact .inr (f.unique e)
    have := congrArg p.h e
    rw [f.level,f.next_h] at this
    omega
  intro i t e
  rcases endpt i t (e ▸ f.join i) with h|h
  · exact h
  rcases endpt t i (e.symm ▸ f.join t) with u|u
  · exact u.symm
  exact (two_steps p.width (i := i) (by rw [← u,← h])).elim

theorem lower_list (g : Geometry G) (i) (v) (e : G.Adj (f.l (finRotate k i)) v) :
    v = f.r (finRotate k i) ∨ v = f.r i ∨ v = f.behind (finRotate k i) := by
  have diff (z) : f.r z ≠ f.behind (finRotate k i) := by
    intro q
    have := congrArg p.h q
    rw [f.upper,f.prev_h] at this
    omega
  exact list_three g (f.join _) (f.bend i) (f.trail _)
    (fun q => next_ne (by have := p.width; omega) i (f.inject g q))
    (diff _) (diff _) v e

end Front

end Zigzag

end
end FourColor.Augment.Local.Port.Height
