import MettapediaFourColor.StraightTriangle

/-!
# What a failed assignment forces at both ends
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxSynthPendingDepth 10
set_option synthInstance.maxSize 4096
variable {x : ℕ → Ink} {n : ℕ} {a b d : Ink}

/-- A back neighbour with a prescribed colour. -/
def Starts (x : ℕ → Ink) (d b : Ink) (n : ℕ) :=
  ∃ a : Ink, a ≠ x 0 ∧ a ≠ d ∧ a ≠ b ∧ ∃ p, Row x a n p ∧ p n ≠ b

theorem spare (s t u : Ink) : ∃ c : Ink, c ≠ s ∧ c ≠ t ∧ c ≠ u :=
  (show ∀ x y z : Ink, ∃ c : Ink, c ≠ x ∧ c ≠ y ∧ c ≠ z by decide +kernel) s t u

/-- A failure under these inequalities uses the fourth colour at the last side vertex.
The four named colours are a, the first side colour, b and d. -/
theorem fourth_end (ok : Proper x a n) (edge : a ≠ b)
    (diff : a ≠ d) (initial : x 0 ≠ b) (other : x 0 ≠ d) (outer : b ≠ d)
    (stuck : ¬ ∃ p, Row x a n p ∧ p n ≠ b) : x n = d := by
  rw [fill_iff ok,not_or,not_not] at stuck
  have sum := (show ∀ u v w z : Ink, u ≠ v → u ≠ w → u ≠ z →
      v ≠ w → v ≠ z → w ≠ z → w+z = u+v by decide +kernel)
    _ _ _ _ ok.1 edge diff initial other outer
  exact add_left_cancel (stuck.2.trans sum.symm)

/-- In an even row the edge to b suffices. For an odd row a
triangle on the back of the strip and a second edge to its tip
give the missing inequality. -/
theorem from_back (side : ∀ i < n, x i ≠ x (i + 1))
    (initial : x 0 ≠ b) (rear : n % 2 = 0 ∨ (x 0 ≠ d ∧ b ≠ d ∧ x n ≠ d)) :
    Starts x d b n := by
  obtain ⟨a,u,v,w⟩ := spare (x 0) d b
  have ok : Proper x a n := ⟨u,side⟩
  refine ⟨a,u,v,w,?_⟩
  by_cases even : n % 2 = 0
  · exact end_triangle ok even w (.inl initial)
  obtain ⟨h,j,k⟩ := rear.resolve_left even
  by_contra stuck
  exact k (fourth_end ok w v initial h j stuck)

end
end FourColor.Augment.Local.Straight
