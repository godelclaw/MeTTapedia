import Mettapedia.Combinatorics.WitnessRigidity.TriangularShare

/-!
# A sharp simultaneous bound at average fibre size five thirds
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

variable {Y : Type*}

theorem sparse (f : Point n → Y) (e : 3 * collisions f ≤ 5 * 3^n) :
    Supports f (3^n * (2/3)) := by
  apply Tensor.by_size
  intro s b q
  obtain ⟨j,r,h,rfl⟩ : ∃ j r : ℕ, r < 3 ∧ s = 3*j+r :=
    ⟨s / 3,s % 3,Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  have t : (3:ℚ) * (∑ x, (b x:ℚ)) ≤ 3^n * (3*j+(r:ℚ)) := by exact_mod_cast q
  have d : 3 * (collisions f:ℚ) ≤ 5 * 3^n := by exact_mod_cast e
  rw [rate_add,mul_comm (rate (3*j)),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (discount j)
    (mul_nonneg (by positivity) (rate_pos _).le)).trans ?_
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
  · refine le_trans ?_ (price_sum f b j)
    apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
    norm_num [rate] at t ⊢
    linarith
  · refine le_trans ?_ (price_sum f b j)
    apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
    norm_num [rate] at t ⊢
    linarith
  refine le_trans ?_ (price_sum f b (j+1))
  rw [pay_add,mul_comm (pay j),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
  norm_num [rate,pay] at t ⊢
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Minor
