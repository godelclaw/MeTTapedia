import Mathlib

/-!
# Compatible choices along an arbitrarily long path

When every incoming choice has a compatible outgoing choice, the choices
compose along a path. The same value is shared by the two constraints
incident to an edge. No independent marginal replacement is made.
-/

namespace FourColor.PathChoiceComposition

noncomputable section

/-- The initial choice is prescribed, and every internal value is shared
between its preceding and following relation. -/
theorem choices {S : Type*} (n : ℕ) (R : ℕ → S → S → Prop)
    (step : ∀ i, i < n → ∀ a, ∃ b, R i a b) (initial : S) :
    ∃ f : ℕ → S, f 0 = initial ∧ ∀ i, i < n → R i (f i) (f (i + 1)) := by
  classical
  let next (i : ℕ) (a : S) := if h : i < n then (step i h a).choose else a
  let f : ℕ → S := Nat.rec initial (fun i a => next i a)
  refine ⟨f, rfl, ?_⟩
  intro i bound
  change R i (f i) (next i (f i))
  simp only [next, dif_pos bound]
  exact (step i bound (f i)).choose_spec

end
end FourColor.PathChoiceComposition
