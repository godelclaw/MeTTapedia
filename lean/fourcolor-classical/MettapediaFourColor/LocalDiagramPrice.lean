import Mathlib.Algebra.BigOperators.Ring.Finset
import MettapediaFourColor.LocalDiagramCut

/-! # Exact total cost and a width obstruction for prescribed diagrams -/

namespace FourColor.Augment.Local.Diagram
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {ι V : Type} [Fintype ι] {G : SimpleGraph V}

theorem bit_price (w : ι → ι → ℕ) (M : ι → SimpleGraph V) (e : Sym2 V) (i j : ι) :
    pay w (live M e) i j = w i j * Departure.tick (M i) (M j) e := by
  simp only [pay,live,Finset.mem_filter,Finset.mem_univ,true_and,Departure.tick]
  split <;> simp_all

variable [Fintype V] [DecidableEq V]

def price (w : ι → ι → ℕ) (M : ι → SimpleGraph V) : ℕ :=
  ∑ i, ∑ j, w i j * (changeEdges (M i) (M j)).card

theorem price_eq (w : ι → ι → ℕ) (M : ι → SimpleGraph V) :
    price w M = ∑ e, cost w (live M e) := by
  unfold cost price
  rw [Finset.sum_comm (f := fun e i => ∑ j, pay w (live M e) i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun e j => pay w (live M e) i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Departure.tick_card,Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => (bit_price w M e i j).symm

/-- An attainable price, using any collection of separate optimal cuts.
They may overlap. The constructed matchings use minimum-size optimizers. -/
theorem attained (D : DiagramData G ι) (w : ι → ι → ℕ)
    (A : Sym2 V → Finset ι) (valid : ∀ e, Eligible D e (A e))
    (cheap : ∀ e B, Eligible D e B → cost w (A e) ≤ cost w B) :
    (∃ M, (∀ i, Valid D i (M i)) ∧ price w M = ∑ e, cost w (A e)) ∧
    ∀ N, (∀ i, Valid D i (N i)) → (∑ e, cost w (A e)) ≤ price w N := by
  obtain ⟨M,h,best⟩ := combine D w
  constructor
  · refine ⟨M,h,?_⟩
    rw [price_eq]
    exact Finset.sum_congr rfl fun e _ => le_antisymm
      ((best e).best _ (valid e)) (cheap _ _ (best e).valid)
  intro N v
  rw [price_eq]
  exact Finset.sum_le_sum fun e _ => cheap e _ (support D v e)

/-- Independent lower bounds on the edge cuts certify a forced wide
link, even when the locations of the changes are left free. -/
theorem overload (D : DiagramData G ι) (w : ι → ι → ℕ) (k : ℕ)
    (lb : Sym2 V → ℕ) (bounds : ∀ e A, Eligible D e A → lb e ≤ cost w A)
    (large : (∑ i, ∑ j, w i j * k) < ∑ e, lb e)
    (M : ι → SimpleGraph V) (valid : ∀ i, Valid D i (M i)) :
    ∃ i j, 0 < w i j ∧ k < (changeEdges (M i) (M j)).card := by
  by_contra! no
  apply large.not_ge
  have low : (∑ e, lb e) ≤ price w M := by
    rw [price_eq]
    exact Finset.sum_le_sum fun e _ => bounds _ _ (support D valid e)
  refine low.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  by_cases z : w i j = 0
  · simp [z]
  exact Nat.mul_le_mul_left _ (no i j (Nat.pos_of_ne_zero z))

end
end FourColor.Augment.Local.Diagram
