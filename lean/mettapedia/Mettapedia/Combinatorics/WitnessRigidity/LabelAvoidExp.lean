import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.LabelCoupon

/-!
# Uniform exponential envelopes for sampling without replacement
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y : Type*} [Fintype Y] {S T A B : Finset Y} {x : Y}

variable {c : ℝ}

omit [Fintype Y] in
theorem enough_left {m a s : ℕ} (hc : 0 ≤ c) (h : (a : ℝ) * (1+c) ≤ c * (m-s : ℝ)) :
    Real.exp (-c) * (↑(m-s) : ℝ) ≤ ↑(m-a-s) := by
  by_cases hs : m ≤ s
  · rw [Nat.sub_eq_zero_of_le hs,Nat.cast_zero,mul_zero]
    positivity
  have ha : a+s ≤ m := by
    by_contra! hn
    have hh : (m : ℝ) < a + (s : ℝ) := by exact_mod_cast hn
    have hs' : (s:ℝ) < m := by exact_mod_cast lt_of_not_ge hs
    nlinarith [mul_le_mul_of_nonneg_left hh.le hc]
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have he : (↑(m-a-s) : ℝ) * (c+1) ≤ ↑(m-a-s) * Real.exp c :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  rw [mul_comm (Real.exp _)]
  apply le_trans _ he
  rw [Nat.cast_sub (le_of_not_ge hs),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  linarith

theorem avoid_lower (hc : 0 ≤ c)
    (h : (A.card : ℝ) * (1+c) ≤ c * (Fintype.card Y - S.card : ℝ)) :
    Real.exp (-(S.card:ℝ)*c) * Fintype.card (Perm Y) ≤ (avoiding A S : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one] at h ⊢
    have ht : (A.card : ℝ) * (1+c) ≤ c * (Fintype.card Y - S.card : ℝ) := by linarith
    have hh := mul_le_mul (ih ht) (enough_left hc ht) (by positivity) (by positivity)
    have hp : (0 : ℝ) < ↑(Fintype.card Y - S.card) := by
      have hb := card_le_univ (insert x S)
      rw [card_insert_of_notMem hx] at hb
      exact_mod_cast Nat.sub_pos_of_lt hb
    apply le_of_mul_le_mul_right _ hp
    rw [← Nat.cast_mul,avoid_step A hx,Nat.cast_mul]
    apply le_trans _ hh
    rw [show -((S.card:ℝ)+1)*c = -(S.card:ℝ)*c + -c by ring,Real.exp_add]
    exact le_of_eq (by ring)

omit [Fintype Y] in
theorem little_left {m a : ℕ} (hc : 0 ≤ c) (h : c * m ≤ (a:ℝ)) (s : ℕ) :
    (↑(m-a-s) : ℝ) ≤ Real.exp (-c) * ↑(m-s) := by
  by_cases hs : m-a ≤ s
  · rw [Nat.sub_eq_zero_of_le hs,Nat.cast_zero]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  rw [Nat.cast_sub (le_of_not_ge hs),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) s)]

theorem avoid_upper (hc : 0 ≤ c) (h : c * Fintype.card Y ≤ (A.card:ℝ)) (S : Finset Y) :
    (avoiding A S : ℝ) ≤ Real.exp (-(S.card:ℝ)*c) * Fintype.card (Perm Y) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    have hh := mul_le_mul ih (little_left hc h S.card) (by positivity) (by positivity)
    have hp : (0 : ℝ) < ↑(Fintype.card Y - S.card) := by
      have hb := card_le_univ (insert x S)
      rw [card_insert_of_notMem hx] at hb
      exact_mod_cast Nat.sub_pos_of_lt hb
    apply le_of_mul_le_mul_right _ hp
    rw [← Nat.cast_mul,avoid_step A hx,Nat.cast_mul]
    apply hh.trans
    rw [show -((S.card:ℝ)+1)*c = -(S.card:ℝ)*c + -c by ring,Real.exp_add]
    exact le_of_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
