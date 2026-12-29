import MettapediaFourColor.LocalPortExchangeJoin
import MettapediaFourColor.LocalPortShiftExact

/-!
# Recognizing a repair with one repeated vertex
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment Shift
namespace Turn

variable {W : Type} {G : SimpleGraph W} {p : W → Ink} {m u v w i j : W}
  {a b : Ink} {B C : W → Prop}

def segment (u v : W) (i : W) := i = u ∨ i = v

/-- All tests refer to the original field. The first pair is u,v.
B includes u and w, and C may meet B along its boundary. There is
no size bound or connectedness requirement on either set. -/
structure Contact (G : SimpleGraph W) (p : W → Ink) (m u v w : W)
    (a b : Ink) (B C : W → Prop) : Prop where
  basis : Basis a b
  initial : Proper (erase G (· = m)) p
  gap : p m = b
  tip : p u = a
  mate : p v = 0
  side : p w = a + b
  triangle : G.Adj u w ∧ G.Adj w v ∧ G.Adj v u
  pair : Sealed G p (segment u v) a
  here : B u
  there : B w
  apart : ¬B v
  second : ∀ i, B i → i ≠ u → p i = 0 ∨ p i = a + b
  last : ∀ i, C i → p i = a ∨ p i = a + b
  split : ∀ i, C i → ¬B i
  rim : ∀ ⦃i j⦄, G.Adj i j → B i → ¬ B j → j ≠ v →
    (i = u → p j ≠ a + b) ∧ (i ≠ u → p i + p j ≠ a + b)
  edge : ∀ ⦃i j⦄, G.Adj i j → C i → ¬ C j →
    ¬ segment u v j ∧ (B j → p j = a + b) ∧ (¬ B j → p i + p j ≠ b)
  gate : ∀ ⦃j⦄, G.Adj m j → j ≠ v ∧ (C j → p j = a) ∧ (¬ C j → j = u ∨ p j ≠ a)

def first (p : W → Ink) (u v : W) (a : Ink) := change p (segment u v) a
def next (p : W → Ink) (u v : W) (a b : Ink) (B : W → Prop) :=
  change (first p u v a) B (a + b)
def third (p : W → Ink) (u v : W) (a b : Ink) (B C : W → Prop) :=
  change (next p u v a b B) C b
def result (p : W → Ink) (m u v : W) (a b : Ink) (B C : W → Prop) :=
  change (third p u v a b B C) (· = m) (a + b)

variable (d : Contact G p m u v w a b B C)
include d
theorem Contact.on_tip : first p u v a u = 0 := by
  rw [first,changed (show segment u v u from .inl rfl),d.tip,(ink_zero _ _).mpr rfl]

theorem Contact.on_mate : first p u v a v = a := by
  rw [first,changed (show segment u v v from .inr rfl),d.mate,zero_add]

theorem Contact.off_gap : ¬segment u v m ∧ ¬B m ∧ ¬C m := by
  have mu : m ≠ u := fun h => d.basis.diff (d.tip.symm.trans ((congrArg p h.symm).trans d.gap))
  have mv : m ≠ v := fun h => d.basis.right (d.gap.symm.trans ((congrArg p h).trans d.mate))
  have diff : b ≠ a + b := fun h => d.basis.left (add_right_cancel
    (h.symm.trans (zero_add b).symm))
  refine ⟨not_or.mpr ⟨mu,mv⟩,fun h => ?_,fun h => ?_⟩
  · have s := d.second m h mu
    rw [d.gap] at s
    exact s.elim d.basis.right diff
  have s := d.last m h
  rw [d.gap] at s
  exact s.elim d.basis.diff.symm diff

theorem Contact.last_off (i) (hi : C i) : ¬ segment u v i := by
  have off : ¬ C v := by
    intro h
    have := d.last v h
    rw [d.mate] at this
    exact this.elim d.basis.left.symm d.basis.third.symm
  rintro (rfl|rfl)
  · exact d.split _ hi d.here
  exact off hi

theorem Contact.on_last (i) (h : C i) : next p u v a b B i = p i := by
  rw [next,untouched (d.split i h),first,untouched (d.last_off i h)]

end Turn

end
end FourColor.Augment.Local.Port.Vertex.Exchange
