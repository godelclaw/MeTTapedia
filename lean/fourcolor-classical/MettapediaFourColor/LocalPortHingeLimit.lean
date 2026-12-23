import MettapediaFourColor.LocalPortHingeUniform

/-!
# At most two thirds of the openings accept an old colour

For any neighbour y of w, restrict the colour of u to those of w
and y. Conditional uniformity bounds the size of this restriction
inside each class. The bound also applies when y has the conflict
colour, leaving just one admissible choice.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {h v u w y : W} {R : Data G}
  {p q : W → Ink} {a : Ink} {P : (W → Ink) → Prop}
local notation "H" => erase G (· = h)

abbrev ready (P : (W → Ink) → Prop) (G : SimpleGraph W) (h v u w y : W) (p : W → Ink) :=
  mark P G h v p ∧ (p u = p w ∨ p u = p y)

private theorem palette (v w y : Ink) :
    (∑ t : Ink, if t ≠ v then (if t = w ∨ t = y then (1:ℤ) else 0) else 0) ≤ 2 := by
  rw [← Triangle.four_eq]
  revert v w y
  decide +kernel

theorem limit [Fintype W] [DecidableEq W] (b : Sides R h v u w) (adj : G.Adj w y)
    (st : Stable H P) (no : ∀ q, P q → ¬Vertex.Proper G q) :
    3 * (∑ p : W → Ink, if ready P G h v u w y p then (1:ℤ) else 0) ≤
      2 * count P G h v := by
  let f (p : W → Ink) (t : Ink) : ℤ := if t = p w ∨ t = p y then 1 else 0
  have localF : Dependent G w f := by
    intro p q eq t
    simp only [f,eq w (.inl rfl),eq y (.inr adj)]
  have a : (∑ p : W → Ink, if ready P G h v u w y p then (1:ℤ) else 0) =
      sumAt P G h v (fun p => f p (p u)) := by
    unfold sumAt
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hz : mark P G h v p
    · simp [ready,eq_true hz,f]
    simp [ready,hz]
  rw [a,uniform b st no localF,count,Finset.mul_sum]
  unfold sumAt
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases e : mark P G h v p
  · rw [ite_eq_left e,ite_eq_left e,mul_one]
    exact palette _ _ _
  rw [ite_eq_right e,ite_eq_right e,mul_zero]

end
end FourColor.Augment.Local.Port.Dual.Moment.Hinge
