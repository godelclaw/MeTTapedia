import MettapediaFourColor.LocalPortExchangeTriangle

/-!
# One agreement becomes no agreement after the first switch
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

variable (d : Contact G p m u v w a b B C)
include d

def finalField (p : W → Ink) (m u v : W) (a b : Ink) (B C : W → Prop) (i : W) :=
  result p m u v a b B C i + a

theorem Contact.delta (i : W) :
    let t := first p u v a i
    let r := result p m u v a b B C i
    r = t ∨ r = t + b ∨ r = t + (a + b) := by
  by_cases z : i = m
  · subst i
    have e : first p u v a m = b := (untouched d.off_gap.1).trans d.gap
    exact .inr (.inr (by rw [d.at_gap,e,add_comm b,shift_twice]))
  dsimp only
  rw [result,untouched (S := (· = m)) z,third]
  by_cases h : C i
  · rw [changed h,next,untouched (d.split _ h)]
    exact .inr (.inl rfl)
  rw [untouched h,next]
  by_cases k : B i
  · exact .inr (.inr (changed k))
  exact .inl (untouched k)

theorem Contact.away : Away G (first p u v a) (finalField p m u v a b B C) := by
  refine ⟨?_,fun i eq => ?_⟩
  · exact fun _ _ e h => d.proper e (add_right_cancel h)
  rw [finalField] at eq
  have move : result p m u v a b B C i = first p u v a i + a := by
    rw [←eq,shift_twice]
  rcases d.delta i with k|k|k
  · exact d.basis.left (add_left_cancel (move.symm.trans (k.trans (add_zero _).symm)))
  · exact d.basis.diff (add_left_cancel (move.symm.trans k))
  have tie := add_left_cancel (k.symm.trans move)
  exact d.basis.right (add_left_cancel (tie.trans (add_zero a).symm))

theorem Contact.only_mate (i : W) :
    finalField p m u v a b B C i = p i ↔ i = v := by
  constructor
  · intro eq
    by_cases h : i = u
    · subst i
      rw [finalField,d.rotation.1,d.side,d.tip] at eq
      exact False.elim (d.basis.third (add_right_cancel (eq.trans (zero_add a).symm)))
    by_contra n
    have off : ¬segment u v i := not_or.mpr ⟨h,n⟩
    exact d.away.2 _ (eq.trans (untouched off).symm)
  rintro rfl
  rw [finalField,d.rotation.2.2,d.tip,d.mate,(ink_zero _ _).mpr rfl]

/-- With a single old conflict away from the first pair, the switched
field has the same conflict and admits the exact three-shift solution. -/
theorem Contact.unlocked {y : W} (bad : Defect G m y p) (e : G.Adj m y) :
    Defect G m y (first p u v a) ∧
    ∃ (l r : Ink) (S : W → Prop), Basis l r ∧ S m ∧ ¬S y ∧
      Shift.Clear G (first p u v a) S l r y := by
  have gap (i : W) (h : p i = b) : first p u v a i = b := by
    have hi : ¬segment u v i := by
      rintro (rfl|rfl)
      · exact d.basis.diff (d.tip.symm.trans h)
      exact d.basis.right (h.symm.trans d.mate)
    exact (untouched hi).trans h
  have start : Defect G m y (first p u v a) := by
    refine ⟨(gap _ d.gap).trans (gap _ (bad.1.symm.trans d.gap)).symm,?_⟩
    intro i j ij eq
    exact bad.2 ij (by_contra fun h => d.pair.preserves ij h eq)
  exact ⟨start,(away_iff start e).mp ⟨_,d.away⟩⟩

end Turn

end
end FourColor.Augment.Local.Port.Vertex.Exchange
