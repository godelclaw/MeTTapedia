import MettapediaFourColor.LocalPortSlopeSwitch

/-!
# Twelve switch comparisons on the common eight-cycle
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section


variable {b : Measure 8}

theorem vanish' (avoid : Avoid b) : b.mass ![0, B, 0, B, 0, C, 0, C] = 0 := by
  refine Nat.eq_zero_of_not_pos (forbid (a := A) (i := 2) avoid (by decide)
    (by decide +kernel) ?_)
  decide +kernel

theorem step1 (avoid : Avoid b) :
    b.mass ![0, A, 0, A, 0, B, 0, C] ≤ b.mass ![0, A, 0, A, 0, B, 0, B] := by
  refine shift (t := ![0, 0, 0, 0, 0, 0, 0, 1]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

theorem step2 (avoid : Avoid b) :
    b.mass ![0, B, 0, C, 0, A, 0, B] ≤
    b.mass ![0, B, 0, B, 0, A, 0, C] + b.mass ![0, B, 0, C, 0, A, 0, C] := by
  rw [← b.total _ A, ← b.total _ A, ← b.total _ A, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have turn : Turn ![0, B, 0, C, 0, A, 0, B] A 7 := by decide +kernel
  by_cases pos : 0 < b.part A ![0, B, 0, C, 0, A, 0, B] m
  · rcases returnsTo avoid turn (by decide +kernel) pos with eq|eq
    · exact Nat.le_add_right_of_le (onReturn (t := ![0, 0, 0, 1, 0, 0, 0, 1]) avoid turn eq
        (by unfold forced changes; decide +kernel) (by decide +kernel))
    exact Nat.le_add_left_of_le (onReturn (t := ![0, 0, 0, 0, 0, 0, 0, 1]) avoid turn eq
        (by unfold forced changes; decide +kernel) (by decide +kernel))
  simp [Nat.eq_zero_of_not_pos pos]

theorem step3 (avoid : Avoid b) :
    b.mass ![0, B, A, B, C, B, 0, A] ≤ b.mass ![0, B, 0, B, C, B, 0, A] := by
  refine shift (t := ![0, 0, 1, 0, 0, 0, 0, 0]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

theorem step4 (avoid : Avoid b) :
    b.mass ![0, B, 0, B, C, B, C, A] ≤ b.mass ![0, B, 0, C, B, C, B, A] := by
  refine shift (t := ![0, 0, 0, 1, 1, 1, 1, 0]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

theorem step5 (avoid : Avoid b) :
    b.mass ![0, B, 0, A, 0, C, 0, C] ≤ b.mass ![0, B, 0, A, 0, C, 0, B] := by
  refine shift (t := ![0, 0, 0, 0, 0, 0, 0, 1]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

theorem step6 (avoid : Avoid b) :
    b.mass ![0, A, 0, B, 0, C, 0, B] + b.mass ![0, A, 0, B, A, B, A, C] ≤
    b.mass ![0, A, 0, B, 0, C, 0, C] + b.mass ![0, A, 0, B, A, C, A, B] := by
  rw [← b.total _ A, ← b.total _ A, ← b.total _ A, ← b.total _ A,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have left : Turn ![0, A, 0, B, 0, C, 0, B] A 7 := by decide +kernel
  have right : Turn ![0, A, 0, B, A, B, A, C] A 7 := by decide +kernel
  by_cases good : m 7 = 2 ∨ m 7 = 6
  · rcases good with eq|eq
    · rw [add_comm (b.part A ![0, A, 0, B, 0, C, 0, C] m)]
      exact add_le_add
        (onReturn (t := ![0, 0, 0, 0, 1, 0, 1, 0]) avoid left eq
        (by unfold forced changes; decide +kernel) (by decide +kernel))
        (onReturn (t := ![0, 0, 0, 0, 1, 1, 1, 0]) avoid right eq
        (by unfold forced changes; decide +kernel) (by decide +kernel))
    exact add_le_add
      (onReturn (t := ![0, 0, 0, 0, 0, 0, 0, 1]) avoid left eq
        (by unfold forced changes; decide +kernel) (by decide +kernel))
      (onReturn (t := ![0, 0, 0, 0, 0, 1, 0, 1]) avoid right eq
        (by unfold forced changes; decide +kernel) (by decide +kernel))
  have hx := Nat.eq_zero_of_not_pos fun pos =>
    good (returnsTo (m := m) avoid left (by decide +kernel) pos)
  have hy := Nat.eq_zero_of_not_pos fun pos =>
    good (returnsTo (m := m) avoid right (by decide +kernel) pos)
  simp [hx, hy]

theorem step7 (avoid : Avoid b) :
    b.mass ![0, B, 0, C, B, A, B, C] ≤ b.mass ![0, B, A, B, C, 0, B, C] := by
  refine shift (t := ![0, 0, 1, 1, 1, 1, 0, 0]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

theorem step8 (avoid : Avoid b) :
    b.mass ![0, A, B, A, B, C, 0, B] + b.mass ![0, A, B, A, C, B, 0, C] ≤
    b.mass ![0, A, B, A, C, B, 0, B] := by
  refine disjoint (i := 1) (j := 7) (k := 5)
    (t := ![0, 0, 0, 0, 1, 1, 0, 0]) (d := ![0, 0, 0, 0, 0, 0, 0, 1])
    avoid (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide) ?_ ?_
    (by decide +kernel) (by decide +kernel)
  all_goals try unfold directs changes
  all_goals decide +kernel

theorem step9 (avoid : Avoid b) :
    b.mass ![0, B, C, B, A, 0, B, A] ≤ b.mass ![0, B, C, B, A, 0, C, A] := by
  refine shift (t := ![0, 0, 0, 0, 0, 0, 1, 0]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

theorem step10 (avoid : Avoid b) :
    b.mass ![0, B, A, B, C, 0, A, C] ≤ b.mass ![0, B, A, B, C, A, 0, C] := by
  refine shift (t := ![0, 0, 0, 0, 0, 1, 1, 0]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

theorem step11 (avoid : Avoid b) :
    b.mass ![0, B, C, B, A, C, 0, C] ≤ b.mass ![0, B, C, B, A, B, 0, C] := by
  refine shift (t := ![0, 0, 0, 0, 0, 1, 0, 0]) avoid ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
