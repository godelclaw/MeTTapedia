import MettapediaFourColor.LocalLadderTariff

/-! Carry a five-edge boundary estimate through a row of any even circumference. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

/-- The area protected by a cut so far, counting outgoing black wires
as part of its cost. In the only tight case an entire pair can remain. -/
def Bound (t c a : ℕ) (w : Stripe k) : Prop :=
  (c = 0 ∧ a = 0 ∧ w.card = 0) ∨
  (c = 3 ∧ a ≤ 1 ∧ (pairs t w).card = 0) ∨
  (c = 4 ∧ a ≤ 2 ∧ (pairs t w).card = 0) ∨
  (c = 5 ∧ a ≤ 3 ∧ (pairs t w).card ≤ 1) ∨
  (c = 5 ∧ a ≤ 5 ∧ (pairs t w).card = 0) ∨
  5 < c

theorem Bound.step {t c a : ℕ} {w : Stripe k} (h : Bound t (c + w.card) a w) (z : Stripe k) :
    Bound (t+1) (c + (changes w z).card + (solo t z).card + z.card) (a + z.card) z := by
  have g := tariff t w z
  have e := rung_count t z
  have f := rung_count (t+1) z
  have p := separated t z
  have u : w.card = 0 → (changes w z).card = z.card := by
    intro m
    simp [changes,Finset.card_eq_zero.mp m]
  unfold Bound at h ⊢
  rcases h with h|h|h|h|h|h
  · have x := u h.2.2
    rcases (show z.card = 0 ∨ z.card = 1 ∨ z.card = 2 ∨ 3 ≤ z.card by omega) with
      z0|z1|z2|z3 <;> omega
  all_goals omega

end
end FourColor.Augment.Local.Ladder
