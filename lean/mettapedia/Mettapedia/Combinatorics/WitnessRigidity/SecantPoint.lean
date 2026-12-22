import Mettapedia.Combinatorics.WitnessRigidity.SecantInteger

/-!
# A supporting plane on the integer lattice of sizes and orders
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Secant
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {n : ℕ}

theorem price_at {h m : ℕ} (a : 1 ≤ h) (p : 0 < m) {c : ℚ}
    (l : (h:ℚ) ≤ c) (u : 4/3 ≤ c) (w : c ≤ (h:ℚ)+1) (b j : ℕ) :
    (2*(h:ℚ)+1-m-c*((b:ℚ)-j))*pay j ≤ h*(h+1:ℚ)*(1/(m:ℚ)*pay b) := by
  have t : 1 ≤ (m:ℚ) := by exact_mod_cast p
  have d : 1 ≤ (h:ℚ) := by exact_mod_cast a
  rw [← mul_assoc,← mul_div_assoc,mul_one]
  rcases le_or_gt j b with g|g
  · rcases (show b = j ∨ b = j+1 ∨ j+2 ≤ b by omega) with rfl|rfl|e
    · apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
      rw [le_div_iff₀ (by positivity)]
      simpa only [sub_self,mul_zero,sub_zero] using adjacent h m
    · rw [pay_add,mul_comm (pay j),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
      rw [Nat.cast_succ,add_sub_cancel_left,mul_one,show pay 1 = 1/3 by norm_num [pay],
        div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith [one_right a p l u]
    have v : (j:ℚ)+2 ≤ b := by exact_mod_cast e
    exact (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (pay_pos _).le).trans
      (mul_nonneg (by positivity) (pay_pos _).le)
  obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ j from g)
  rw [show j = b+(v+1) by omega,pay_add,← mul_assoc,mul_right_comm,Nat.cast_add,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
  rw [pay,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  cases v with
  | zero =>
    push_cast
    norm_num
    nlinarith [one_left a m]
  | succ v =>
    rw [Nat.cast_succ]
    have f : (2*(h:ℚ)+1-m-c*((b:ℚ)-(b+(v+1+1:ℚ))))*m ≤
        (2*(h:ℚ)+1-m+(h+1:ℚ)*(v+2:ℚ))*m :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    refine f.trans ?_
    nlinarith [far_left a v,sq_nonneg (2*(h:ℚ)+1+(h+1:ℚ)*(v+2:ℚ)-2*m)]

end Mettapedia.Combinatorics.WitnessRigidity.Secant
