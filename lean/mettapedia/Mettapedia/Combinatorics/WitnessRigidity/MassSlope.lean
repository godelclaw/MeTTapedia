import Mettapedia.Combinatorics.WitnessRigidity.MassLift

/-!
# Supporting lines for exponential weights at integer orders
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

theorem left {a j : ℕ} (u : a ≤ j) :
    (1+2*((j:ℚ)-a)) * pay j ≤ pay a := by
  induction j, u using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [pay_add, show pay 1 = 1/3 by norm_num [pay],Nat.cast_succ]
    have b : (a : ℚ) ≤ j := by exact_mod_cast h
    linarith [mul_nonneg (sub_nonneg.mpr b) (pay_pos j).le]

theorem right {a j : ℕ} (u : j ≤ a) :
    (1-2/3*((a:ℚ)-j)) * pay j ≤ pay a := by
  induction a, u using Nat.le_induction with
  | base => simp
  | succ a h ih =>
    rw [pay_add, show pay 1 = 1/3 by norm_num [pay],Nat.cast_succ]
    have b : (j : ℚ) ≤ a := by exact_mod_cast h
    linarith [mul_nonneg (sub_nonneg.mpr b) (pay_pos j).le]

theorem tangent (a j : ℕ) {m t c : ℚ} (p : 0 ≤ m)
    (lo : 2*m/9 ≤ t) (hi : t ≤ 2*m)
    (one : c ≤ m) (two : c ≤ m/3+t) :
    (c - t * ((a:ℚ)-j)) * pay j ≤ m * pay a := by
  rcases le_or_gt a j with h|h
  · have b : (a : ℚ) ≤ j := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (left h) p)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr b)]) (pay_pos _).le
  have b : (j : ℚ) + 1 ≤ a := by exact_mod_cast h
  have u := right (show j+1 ≤ a from h)
  rw [pay_add,show pay 1 = 1/3 by norm_num [pay],Nat.cast_succ] at u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u p)
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (pay j)]
  exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr b)]) (pay_pos _).le

theorem discount (j : ℕ) : rate (3*j) ≤ pay j := by
  unfold pay rate
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem tangent_sum {k : ℕ} {μ c : Point k → ℚ} {t : ℚ}
    (j r : ℕ) (b : Point k → ℕ) (h : 3 * (∑ i, b i) ≤ 3^k * (3*j+r))
    (p : ∀ i, 0 ≤ μ i) (z : 0 ≤ t)
    (lo : ∀ i, 2 * μ i / 9 ≤ t) (hi : ∀ i, t ≤ 2 * μ i)
    (one : ∀ i, c i ≤ μ i) (two : ∀ i, c i ≤ μ i / 3 + t) :
    ((∑ i, c i) - t * (3^k * (r:ℚ)/3)) * pay j ≤ ∑ i, μ i * pay (b i) := by
  have e : (3:ℚ) * (∑ i, (b i : ℚ)) ≤ 3^k * (3*j+(r:ℚ)) := by exact_mod_cast h
  have v := sum_le_sum (s := univ) fun i _ =>
    tangent (b i) j (p i) (lo i) (hi i) (one i) (two i)
  rw [← sum_mul,sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,show Fintype.card (Point k) = 3^k by simp [Point],Nat.cast_pow,Nat.cast_ofNat] at v
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pay_pos j).le) v
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (by linarith) z

end Mettapedia.Combinatorics.WitnessRigidity.Mass
