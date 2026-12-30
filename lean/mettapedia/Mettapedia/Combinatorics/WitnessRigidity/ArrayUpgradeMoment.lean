import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeRemainder

/-!
# Bounding accumulated rounding loss by the first moment of a histogram
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


theorem capped_moment {e : ℕ → ℕ} (he : ∀ i, 2*e i ≤ u) (m : ℕ) :
    2*(∑ i ∈ range m, e i)^2 ≤ u * ∑ i ∈ range m, (2*i+1)*e i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ]
    have hc : 2*(∑ i ∈ range m, e i) ≤ m*u := by
      rw [mul_sum]
      exact (sum_le_sum (fun i _ => he i)).trans_eq (by simp)
    nlinarith [Nat.mul_le_mul_right (e m) hc,Nat.mul_le_mul_right (e m) (he m)]

variable [Fintype I]

def level (f : I → ℕ) (j : ℕ) := univ.filter fun i => f i = j

def loss (f : I → ℕ) (u m : ℕ) :=
  ∑ j ∈ range m, min (u/2) (level f j).card

theorem level_sum {f : I → ℕ} (hm : ∀ i, f i < m) (w : ℕ → ℕ) :
    ∑ j ∈ range m, w j*(level f j).card = ∑ i, w (f i) := by
  have he : ∀ i ∈ (univ : Finset I), f i ∈ range m := fun i _ => mem_range.mpr (hm i)
  rw [← sum_fiberwise_of_maps_to he (fun i => w (f i))]
  apply sum_congr rfl
  intro j _
  unfold level
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem loss_sq {f : I → ℕ} (hm : ∀ i, f i < m) :
    2*(loss f u m)^2 ≤ u * ∑ i, (2*f i+1) := by
  rw [← level_sum hm (fun j => 2*j+1)]
  apply (capped_moment (e := fun j => min (u/2) (level f j).card)
    (u := u) (fun _ => by omega) m).trans
  exact Nat.mul_le_mul_left u (sum_le_sum fun _ _ =>
    Nat.mul_le_mul_left _ (min_le_right ..))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
