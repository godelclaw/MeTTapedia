import MettapediaFourColor.LocalPortZigzagPrepare

/-!
# Drawing the ring between two arrays of spokes
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

abbrev Slot (k : ℕ) := Rails.Port (Fin k)

/-- The two rows alternate around an actual cycle. Each vertex has a
spoke whose other endpoint is off that cycle. -/
structure Hoop (G : SimpleGraph V) (k : ℕ) where
  width : 2 ≤ k
  atV : Slot k → V
  out : Slot k → V
  inj : Function.Injective atV
  away : ∀ i j, out i ≠ atV j
  spoke : ∀ i, G.Adj (atV i) (out i)
  rung : ∀ i, G.Adj (atV (true,i)) (atV (false,i))
  diag : ∀ i, G.Adj (atV (false,i)) (atV (true,finRotate k i))

namespace Hoop
variable (h : Hoop G k)

def rim (t : Slot k) :=
  s(h.atV (false,t.2),h.atV (true,if t.1 then t.2 else finRotate k t.2))

theorem distinct : Function.Injective h.rim := by
  rintro ⟨b,i⟩ ⟨c,j⟩ e
  rcases Sym2.eq_iff.mp e with u|u
  · have eq : i = j := (Prod.mk.inj (h.inj u.1)).2
    subst j
    have := (Prod.mk.inj (h.inj u.2)).2
    have n := next_ne h.width i
    cases b <;> cases c
    · rfl
    · exact (n this).elim
    · exact (n this.symm).elim
    rfl
  exact Bool.noConfusion (Prod.mk.inj (h.inj u.1)).1

def install (f : Sym2 V → Ink) (a z : Fin k → Colour) :=
  Function.extend h.rim
    (fun s => shade (if s.1 then z s.2 else a (finRotate k s.2))) f

theorem inside (f : Sym2 V → Ink) (a z : Fin k → Colour) (i : Slot k) :
    h.install f a z (h.rim i) = shade (if i.1 then z i.2 else a (finRotate k i.2)) :=
  h.distinct.extend_apply _ _ _

theorem outside (f : Sym2 V → Ink) (a z : Fin k → Colour) {x : V}
    (b : ∀ i, x ≠ h.atV i) (y : V) :
    h.install f a z s(x,y) = f s(x,y) := by
  apply Function.extend_apply'
  rintro ⟨i,u⟩
  rcases Sym2.eq_iff.mp u with v|v
  · exact b _ v.1.symm
  exact b _ v.2.symm

end Hoop

end Zigzag

end
end FourColor.Augment.Local.Port.Height
