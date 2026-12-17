import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering polynomial coefficients from a grid away from zero

For a polynomial of degree at most n, the loss from recovering any coefficient
from n + 1 equally spaced values in [1/2, 1] is at most exponential in n.
The same bound applies to approximate values with a uniform error allowance.
-/

noncomputable section
set_option autoImplicit false

open Finset Polynomial
namespace Mettapedia.Analysis.GridInterpolation

/-- Nodes of the positive half of the unit interval. -/
def node (n i : ℕ) : ℝ := 1/2 + i / (2 * (n : ℝ))

lemma node_mem {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : node n i ∈ Set.Icc (1/2) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  unfold node
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith

lemma node_injective {n : ℕ} (hn : 0 < n) : Function.Injective (node n) := by
  intro i j h
  have e : (i : ℝ) = j := (div_left_inj' (by positivity : 2 * (n : ℝ) ≠ 0)).mp
    (add_left_cancel (show node n i = node n j from h))
  exact_mod_cast e

private lemma below (i : ℕ) : ∏ j ∈ range i, |(i : ℝ) - j| = i.factorial := by
  rw [← prod_range_add_one_eq_factorial, prod_natCast,
    ← prod_range_reflect (fun j => ((j + 1 : ℕ) : ℝ)) i]
  refine prod_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [show i - 1 - j + 1 = i - j by omega, Nat.cast_sub h.le,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]

private lemma distances {n i : ℕ} (hi : i ≤ n) :
    ∏ j ∈ (range (n+1)).erase i, |(i : ℝ) - j| = i.factorial * (↑(n-i).factorial : ℝ) := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ n ih =>
    rcases hi.eq_or_lt with h | h
    · subst i
      rw [range_add_one, erase_insert (by simp)]
      rw [below]; simp
    · have h' : i ≤ n := by omega
      rw [range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ih h',
        show n + 1 - i = (n - i) + 1 by omega, Nat.factorial_succ,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le)),
        Nat.cast_mul, Nat.cast_add (n - i), Nat.cast_sub h']
      push_cast
      ring

private lemma denominator {n i : ℕ} (hi : i ≤ n) :
    ∏ j ∈ (range (n+1)).erase i, |node n i - node n j| =
      i.factorial * (↑(n-i).factorial : ℝ) / (2 * (n : ℝ)) ^ n := by
  have hc : #((range (n+1)).erase i) = n := by
    rw [card_erase_of_mem (by simp [hi]), card_range, Nat.add_sub_cancel]
  simp only [node, add_sub_add_left_eq_sub, ← sub_div, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)), prod_div_distrib, prod_const,
    hc, distances hi]

private lemma numerator {s : Finset ℕ} {v : ℕ → ℝ} (hv : ∀ i ∈ s, |v i| ≤ 1) (k : ℕ) :
    |(∏ i ∈ s, (X - C (v i))).coeff k| ≤ (2 : ℝ) ^ #s := by
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert i s hi ih =>
    have ht := ih (fun j hj => hv j (mem_insert_of_mem hj))
    have hu := hv i (mem_insert_self _ _)
    let p : ℝ[X] := ∏ j ∈ s, (X - C (v j))
    rw [prod_insert hi, card_insert_of_notMem hi, sub_mul, coeff_sub, coeff_C_mul]
    have hX : |(X * p).coeff k| ≤ 2 ^ #s := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul]; exact ht k
    refine (abs_sub _ _).trans ?_
    have hmul : |v i * p.coeff k| ≤ 2 ^ #s := by
      rw [abs_mul]
      exact (mul_le_mul hu (ht k) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    rw [pow_succ]
    exact (add_le_add hX hmul).trans (by linarith)

private lemma basis_bound {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) (k : ℕ) :
    |(Lagrange.basis (range (n+1)) (node n) i).coeff k| ≤
      ((4 * (n : ℝ)) ^ n / n.factorial) * n.choose i := by
  let s := (range (n+1)).erase i
  have hc : #s = n := by
    unfold s
    rw [card_erase_of_mem (by simp [hi]), card_range, Nat.add_sub_cancel]
  have hv : ∀ j ∈ s, |node n j| ≤ 1 := by
    intro j hj
    have h := node_mem hn (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj)))
    exact (abs_of_nonneg (le_trans (by norm_num) h.1)).le.trans h.2
  have hnum := numerator hv k
  rw [hc] at hnum
  have hprod : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  simp only [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, ← map_prod,
    prod_inv_distrib, coeff_C_mul, abs_mul, abs_inv, abs_prod, denominator hi]
  refine (mul_le_mul_of_nonneg_left hnum (by positivity)).trans ?_
  have hi' : (0 : ℝ) < i.factorial := by positivity
  have ht : (0 : ℝ) < (n-i).factorial := by positivity
  have hf : (0 : ℝ) < n.factorial := by positivity
  rw [inv_div]
  apply le_of_eq
  field_simp
  rw [← hprod, mul_pow, mul_pow, show (4 : ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
  generalize (2 : ℝ)^n = x
  ring

/-- All coefficients are controlled using only nodes in the upper half interval. -/
theorem coeff_le {n : ℕ} (hn : 0 < n) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ≤ n, |p.eval (node n i)| ≤ B) (k : ℕ) :
    |p.coeff k| ≤ B * (8 * Real.exp 1) ^ n := by
  have hd : p.degree < ↑(#(range (n+1))) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have he := Lagrange.eq_interpolate (node_injective hn).injOn hd
  have hexp : (n : ℝ) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp n (by positivity) n
  have hsum : ∑ i ∈ range (n+1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  conv_lhs => rw [he, Lagrange.interpolate_apply, finsetSum_coeff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), B * (((4 * (n : ℝ)) ^ n / n.factorial) * n.choose i) := by
      refine sum_le_sum fun i hi => ?_
      have ht := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [coeff_C_mul, abs_mul]
      exact mul_le_mul (h i ht) (basis_bound hn ht k) (abs_nonneg _) hB
    _ = B * (8 ^ n * ((n : ℝ) ^ n / n.factorial)) := by
      rw [← mul_sum, ← mul_sum, hsum, mul_pow, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hB

/-- A coefficient which exceeds the interpolation loss and the truncation
error forces a large value of the underlying function at a physical node. -/
theorem exists_large {n : ℕ} (hn : 0 < n) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {f : ℝ → ℝ} {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h : ∀ x ∈ Set.Icc (1/2 : ℝ) 1, |p.eval x - f x| ≤ ε) {k : ℕ}
    (hk : (B + ε) * (8 * Real.exp 1) ^ n < |p.coeff k|) :
    ∃ i ≤ n, B < |f (node n i)| := by
  by_contra! hsmall
  refine hk.not_ge (coeff_le hn hp (add_nonneg hB hε) (fun i hi => ?_) k)
  have hs := h (node n i) (node_mem hn hi)
  have ht := abs_add_le (f (node n i)) (p.eval (node n i) - f (node n i))
  rw [add_sub_cancel] at ht
  exact ht.trans (add_le_add (hsmall i hi) hs)

end Mettapedia.Analysis.GridInterpolation
