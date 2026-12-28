import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityModel

/-!
# The exact price loss is a weighted sum of minima
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

theorem fine_value (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) (s : Finset I)
    (hp : ∀ i, 0 ≤ p i) : value (fine r w) s p = 0 := by
  apply sum_eq_zero
  rintro ⟨e,j⟩ _
  apply le_antisymm
  · apply sup'_le
    intro a _
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i) (by
      simp only [fine]
      split_ifs <;> simp [hw])
  by_cases hz : w e = 0
  · obtain ⟨a⟩ := ‹Nonempty A›
    apply le_trans _ (at_most _ _ _ _ a)
    simp [reward,cost,fine,hz]
  obtain ⟨a,h⟩ := ha e hz j
  apply le_trans _ (at_most _ _ _ _ a)
  exact le_of_eq (sum_eq_zero (fun i _ => by
    by_cases hj : j = i
    · subst i
      simp [fine,h]
    simp [fine,hj])).symm

omit [Fintype I] [Fintype E] [Fintype A] [Nonempty A] in
theorem merged_reward (r : E → A → I) (w : E → ℝ) (s : Finset I) (p : I → ℝ) (e : E)
    (a : A) : reward (merged r w) s p e a = -(w e * cut s p (r e a)) := by
  simp [reward,cost,merged,mul_ite,cut,mul_comm]
  split <;> simp

omit [Fintype I] in
theorem merged_value (r : E → A → I) (hw : ∀ e, 0 ≤ w e) (s : Finset I) (p : I → ℝ) :
    value (merged r w) s p = -damage r w (cut s p) := by
  rw [value,damage,← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  apply le_antisymm
  · apply sup'_le
    intro a _
    rw [merged_reward]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (low_le _ _ _ _) (hw e))
  obtain ⟨a,h⟩ := attained_low r e (cut s p)
  rw [h,← merged_reward]
  exact at_most _ _ _ _ _

theorem price_test (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) (s : Finset I)
    (hp : ∀ i, 0 ≤ p i) :
    value (fine r w) s p ≤ value (coarse (fine r w) (observe Prod.fst)) s p + cost s p ε ↔
      damage r w (cut s p) ≤ cost s p ε := by
  rw [forget,fine_value ha hw s hp,merged_value r hw]
  constructor <;> intro h <;> linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
