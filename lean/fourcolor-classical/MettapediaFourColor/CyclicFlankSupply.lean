import Mathlib

/-!
# A separated outgoing flank in a cyclic link

At a vertex of degree at least five, either side of an outgoing edge can
be used as a corridor flank. One of those sides is separated from the
incoming direction by at least one unused link position.
-/

namespace FourColor.CyclicFlankSupply

theorem flank_exists {n : ℕ} [NeZero n] (large : 5 ≤ n)
    (p q : Fin n) (different : p ≠ q) :
    ∃ c : Fin n, (c = q - 1 ∨ c = q + 1) ∧
      c ≠ p ∧ c ≠ p - 1 ∧ c ≠ p + 1 := by
  by_contra absent
  push Not at absent
  have left := absent (q - 1) (Or.inl rfl)
  have right := absent (q + 1) (Or.inr rfl)
  have one : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have pm := Fin.intCast_val_sub_eq_sub_add_ite p (1 : Fin n)
  have qm := Fin.intCast_val_sub_eq_sub_add_ite q (1 : Fin n)
  have pp := Fin.val_add_eq_ite p (1 : Fin n)
  have qp := Fin.val_add_eq_ite q (1 : Fin n)
  simp only [one, Fin.le_iff_val_le_val] at pm qm pp qp
  simp only [Fin.ext_iff] at left right different
  split_ifs at pm qm pp qp <;> omega

/-- One of two consecutive outgoing directions avoids the incoming
direction and its immediate neighbours, provided the incoming direction
is different from both choices. -/
theorem adjacent_pair_choice {n : ℕ} [NeZero n] (large : 4 ≤ n)
    (p q : Fin n) (first : p ≠ q) (second : p ≠ q + 1) :
    ∃ c : Fin n, (c = q ∨ c = q + 1) ∧ c ≠ p ∧ c ≠ p - 1 ∧ c ≠ p + 1 := by
  by_contra absent
  push Not at absent
  have left := absent q (Or.inl rfl)
  have right := absent (q + 1) (Or.inr rfl)
  have one : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have pm := Fin.intCast_val_sub_eq_sub_add_ite p (1 : Fin n)
  have pp := Fin.val_add_eq_ite p (1 : Fin n)
  have qp := Fin.val_add_eq_ite q (1 : Fin n)
  simp only [one, Fin.le_iff_val_le_val] at pm pp qp
  simp only [Fin.ext_iff] at left right first second
  split_ifs at pm pp qp <;> omega

/-- Nonconsecutive selected spokes supply a compatible choice for every
incoming corridor orientation. This is the local step used along the
minimum parity forest. -/
theorem path_turn_choice {n : ℕ} [NeZero n] (large : 5 ≤ n)
    (p q r : Fin n) (different : p ≠ q)
    (before : p ≠ q - 1) (after : p ≠ q + 1)
    (incoming : r = p ∨ r = p + 1) :
    ∃ c : Fin n, (c = q ∨ c = q + 1) ∧ c ≠ r ∧ c ≠ r - 1 ∧ c ≠ r + 1 := by
  apply adjacent_pair_choice (by omega) r q
  · rcases incoming with rfl | rfl
    · exact different
    · intro same
      apply before
      have h := congrArg (fun x : Fin n => x - 1) same
      simpa only [add_sub_cancel_right] using h
  · rcases incoming with rfl | rfl
    · exact after
    · exact fun h => different (add_right_cancel h)

/-- The same choice in the opposite cyclic convention. -/
theorem path_turn_choice_previous {n : ℕ} [NeZero n] (large : 5 ≤ n)
    (p q r : Fin n) (different : p ≠ q)
    (before : p ≠ q - 1) (after : p ≠ q + 1)
    (incoming : r = p ∨ r = p - 1) :
    ∃ c : Fin n, (c = q ∨ c = q - 1) ∧ c ≠ r ∧ c ≠ r - 1 ∧ c ≠ r + 1 := by
  have diff : p - 1 ≠ q - 1 := fun h => different (sub_left_inj.mp h)
  have bef : p - 1 ≠ (q - 1) - 1 := by
    intro h
    apply before
    exact sub_left_inj.mp h
  have aft : p - 1 ≠ (q - 1) + 1 := by
    intro h
    apply after
    have eq := congrArg (fun x : Fin n => x + 1) h
    simpa only [sub_add_cancel] using eq
  have inc : r = p - 1 ∨ r = (p - 1) + 1 := by
    simpa only [sub_add_cancel] using incoming.symm
  obtain ⟨c, choices, rest⟩ := path_turn_choice large (p - 1) (q - 1) r diff bef aft inc
  exact ⟨c, by simpa only [sub_add_cancel] using choices.symm, rest⟩

end FourColor.CyclicFlankSupply
