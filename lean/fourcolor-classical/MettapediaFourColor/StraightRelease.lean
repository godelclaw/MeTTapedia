import MettapediaFourColor.StraightReturn

/-!
# A change across the two halves of the palette releases the row
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxSynthPendingDepth 10
set_option synthInstance.maxSize 4096
variable {x y : ℕ → Ink} {n : ℕ} {a d : Ink}

/-- A fixed first colour partitions the palette into two pairs.
If both rows still fail, every change must stay in its original pair. -/
theorem same_pair (u : Proper x a n) (v : Proper y a n) (base : y 0 = x 0)
    (hx : ¬ Repeat x a n) (hy : ¬ Repeat y a n) (i : ℕ) (h : i ≤ n) :
    y i = x i ∨ y i + x i = a + x 0 := by
  have move (t : ℕ → Ink) (ok : Proper t a n) (no : ¬ Repeat t a n) :
      (t i = a ∨ t i = t 0) ↔ i % 2 = 0 :=
    alternating ⟨ok.1,fun j l => ok.2 j (by omega)⟩
      (fun ⟨j,l,e⟩ => no ⟨j,by omega,e⟩)
  have link := (move y v hy).trans (move x u hx).symm
  rw [base] at link
  exact (show ∀ a b t w : Ink, a ≠ b → ((t = a ∨ t = b) ↔ (w = a ∨ w = b)) →
    t = w ∨ t + w = a + b by decide +kernel) _ _ _ _ u.1 link

theorem release (u : Proper x a n) (v : Proper y a n) (base : y 0 = x 0)
    (away : d ≠ 0) (cross : d ≠ a + x 0)
    (hit : ∃ i ≤ n, y i = x i + d) (b c : Ink) :
    (∃ p, Row x a n p ∧ p n ≠ b) ∨ ∃ p, Row y a n p ∧ p n ≠ c := by
  rw [fill_iff u,fill_iff v]
  by_cases rx : Repeat x a n
  · exact .inl (.inl rx)
  by_cases ry : Repeat y a n
  · exact .inr (.inl ry)
  obtain ⟨i,h,e⟩ := hit
  have at_i := same_pair u v base rx ry i h
  rw [e] at at_i
  have change : x i + d + x i = d := by rw [add_comm (x i),add_assoc,ink_twice,add_zero]
  rcases at_i with eq|eq
  · exact (away (add_left_cancel (eq.trans (add_zero _).symm))).elim
  exact (cross (change.symm.trans eq)).elim

end
end FourColor.Augment.Local.Straight
