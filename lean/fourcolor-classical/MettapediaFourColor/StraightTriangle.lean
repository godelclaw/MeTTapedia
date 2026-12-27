import MettapediaFourColor.StraightRow

/-!
# A triangle at either end frees every even row
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxSynthPendingDepth 10
set_option synthInstance.maxSize 4096
variable {x : ℕ → Ink} {a b : Ink} {n : ℕ}

/-- Until a repeated difference, each step crosses the partition
of the palette into the starting pair and its complement. -/
theorem alternating (ok : Proper x a n) (no : ¬Repeat x a n) :
    (x n = a ∨ x n = x 0) ↔ n % 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih ok.drop (fun ⟨i,l,e⟩ => no ⟨i,by omega,e⟩)
    have flip := (show ∀ s t u v : Ink, s ≠ t → u ≠ v → u+v ≠ s+t →
        ((v = s ∨ v = t) ↔ ¬ (u = s ∨ u = t)) by decide +kernel)
      a (x 0) (x n) (x (n + 1)) ok.1 (ok.2 _ (by omega))
      (fun e => no ⟨n,by omega,e⟩)
    rw [flip,prev]
    omega

/-- On an even row with adjacent endpoints, the only failure
forces the first side colour to equal the far endpoint's colour
and the last side colour to equal the near endpoint's colour. -/
theorem obstruction (ok : Proper x a n) (even : n % 2 = 0) (edge : a ≠ b)
    (stuck : ¬ ∃ p, Row x a n p ∧ p n ≠ b) : x 0 = b ∧ x n = a := by
  rw [fill_iff ok,not_or,not_not] at stuck
  rcases (alternating ok stuck.1).mpr even with h|h
  · have eq := stuck.2
    rw [h,add_comm a] at eq
    exact ⟨(add_right_cancel eq).symm,h⟩
  have eq := stuck.2
  rw [h] at eq
  exact (edge (add_right_cancel eq).symm).elim

theorem end_triangle (ok : Proper x a n) (even : n % 2 = 0) (edge : a ≠ b)
    (gap : x 0 ≠ b ∨ x n ≠ a) : ∃ p, Row x a n p ∧ p n ≠ b := by
  by_contra stuck
  obtain ⟨h,j⟩ := obstruction ok even edge stuck
  exact gap.elim (fun f => f h) (fun f => f j)

theorem odd_loop (ok : Proper x a n) (odd : n % 2 = 1) :
    ∃ p, Row x a n p ∧ p n ≠ a := by
  rw [fill_iff ok]
  by_cases h : Repeat x a n
  · exact .inl h
  exact .inr fun e => by
    have := (alternating ok h).mp (.inr (add_left_cancel e))
    omega

end
end FourColor.Augment.Local.Straight
