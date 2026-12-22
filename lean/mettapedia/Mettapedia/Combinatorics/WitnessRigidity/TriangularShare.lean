import Mettapedia.Combinatorics.WitnessRigidity.TriangularEnergy

/-!
# The supporting line for integral fibre sizes and integral orders
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

theorem price_square (v : ℕ) :
    (9 + 4*((v:ℚ)+1))^2 ≤ 72 * 3^(v+1) := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    rw [pow_succ _ (v+1),Nat.cast_succ]
    nlinarith [show 0 ≤ (v:ℚ) by positivity]

theorem price_base {m : ℕ} (p : 0 < m) : (3-(m:ℚ))/2 ≤ 1/m := by
  rw [le_div_iff₀ (by positivity)]
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl|e
  · norm_num
  have t : 2 ≤ (m:ℚ) := by exact_mod_cast e
  nlinarith

theorem price_point {m : ℕ} (p : 0 < m) (b j : ℕ) :
    ((3-(m:ℚ))/2 - 2/3*((b:ℚ)-j)) * pay j ≤ 1/(m:ℚ) * pay b := by
  rcases le_or_gt j b with a|a
  · have x : (j:ℚ) ≤ b := by exact_mod_cast a
    have e : (1:ℚ)/m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast p) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Mass.right a) (by positivity))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
    nlinarith [price_base p]
  obtain ⟨v,h⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ j from a)
  rw [show j = b+(v+1) by omega,pay_add,← mul_assoc,mul_right_comm, Nat.cast_add,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
  rw [pay,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_div,
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  nlinarith [price_square v,sq_nonneg (6*(m:ℚ) - (9+4*((v:ℚ)+1)))]

variable {Y : Type*}

theorem price_sum (f : Point n → Y) (b : Point n → ℕ) (j : ℕ) :
    ((3*3^n - (collisions f:ℚ))/2 - 2/3*((∑ x, (b x:ℚ))-3^n*j)) * pay j ≤
      ∑ x, share f x * pay (b x) := by
  have y := sum_le_sum (s := univ) (fun x _ => price_point
    (card_pos.mpr (show (cell f (f x)).Nonempty from ⟨_,member f x⟩)) (b x) j)
  simp only [← sum_mul,← mul_sum,div_eq_mul_inv,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,show Fintype.card (Point n) = 3^n by simp [Point],Nat.cast_pow,Nat.cast_ofNat] at y
  unfold share collisions
  push_cast
  simpa only [div_eq_mul_inv,mul_comm (3:ℚ) (3^n)] using y

end Mettapedia.Combinatorics.WitnessRigidity.Minor
