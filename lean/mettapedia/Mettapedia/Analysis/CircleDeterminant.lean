import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Shifted determinants on a periodic line

A fixed total phase is distributed equally over the links. For a positive
transverse mass the entire response comes from a winding factor. At zero
mass the unshifted zero label is omitted from both products.
-/

set_option autoImplicit false
noncomputable section

open Finset Polynomial
namespace Mettapedia.Analysis.CircleDeterminant

variable {n : ℕ}

lemma factors (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (∏ j ∈ range n, (X - C (ζ^j))) = X^n - 1 := by
  simpa only [mul_one, map_one] using (X_pow_sub_C_eq_prod hζ hn (one_pow n)).symm

lemma reduced_factors (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (∏ j ∈ (range n).erase 0, (X - C (ζ^j))) = ∑ j ∈ range n, X^j := by
  apply mul_left_cancel₀ (show (X : ℂ[X]) - 1 ≠ 0 by
    simpa using X_sub_C_ne_zero (1:ℂ))
  have h := factors hn hζ
  rw [← mul_prod_erase _ _ (mem_range.mpr hn), pow_zero, map_one] at h
  rw [h, mul_geom_sum]

def phase (t : ℝ) := Complex.exp (t * Complex.I)
def symbol (t : ℝ) := 2 * (1 - Real.cos t)
def mode (n j : ℕ) (t : ℝ) := t / n - 2 * Real.pi / n * j

lemma phase_pow (t : ℝ) (n : ℕ) : phase t ^ n = phase (t * n) := by
  unfold phase
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

lemma primitive (hn : 0 < n) : IsPrimitiveRoot (phase (2 * Real.pi / n)) n := by
  have he : phase (2 * Real.pi / n) = Complex.exp (2 * Real.pi * Complex.I / n) := by
    unfold phase
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    congr 1
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp n hn.ne'

lemma phase_diff (r a b : ℝ) :
    Complex.normSq ((r:ℂ) * phase a - phase b) = (1-r)^2 + r * symbol (a-b) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, phase, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, symbol, Real.cos_sub]
  linear_combination r^2 * Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

lemma phase_zero : phase 0 = 1 := by simp [phase]

def determinant (n : ℕ) (m t : ℝ) := ∏ j ∈ range n, (m + symbol (mode n j t))

theorem winding (hn : 0 < n) {m r : ℝ} (hm : r * m = (1-r)^2) (t : ℝ) :
    r^n * determinant n m t = (1-r^n)^2 + r^n * symbol t := by
  let z := (r:ℂ) * phase (t/n)
  have he := congrArg (eval z) (factors hn (primitive hn))
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_one] at he
  have hp : z^n = (r^n:ℝ) * phase t := by
    unfold z
    rw [mul_pow, phase_pow, div_mul_cancel₀ _ (by positivity),
      Complex.ofReal_pow]
  rw [hp] at he
  have h := congrArg Complex.normSq he
  rw [map_prod, ← phase_zero, phase_diff, sub_zero] at h
  rw [← h, determinant, show r^n = ∏ _j ∈ range n, r by simp,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold z
  rw [phase_pow, phase_diff, mul_add, hm]
  rfl

def reduced (n : ℕ) (t : ℝ) := ∏ j ∈ (range n).erase 0, symbol (mode n j t)

theorem reduced_eq (hn : 0 < n) (t : ℝ) :
    reduced n t = ‖∑ j ∈ range n, phase (t/n)^j‖ ^ 2 := by
  have he := congrArg (eval (phase (t/n))) (reduced_factors hn (primitive hn))
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_finsetSum] at he
  rw [← he, ← Complex.normSq_eq_norm_sq, map_prod]
  apply prod_congr rfl
  intro j _
  rw [phase_pow]
  simpa [mode] using (phase_diff 1 (t/n) (2 * Real.pi / n * j)).symm

lemma reduced_zero (hn : 0 < n) : reduced n 0 = (n:ℝ)^2 := by
  simp [reduced_eq hn, phase_zero]

lemma symbol_bounds (t : ℝ) : 0 ≤ symbol t ∧ symbol t ≤ t^2 := by
  unfold symbol
  constructor
  · linarith [Real.cos_le_one t]
  · linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

lemma log_winding (hn : 0 < n) {m r : ℝ} (hr : 0 < r) (hu : r < 1)
    (hm : r * m = (1-r)^2) (t : ℝ) :
    let a := Real.log (determinant n m t / determinant n m 0)
    0 ≤ a ∧ a ≤ r^n / (1-r^n)^2 * t^2 := by
  have hk : 0 < (1-r^n)^2 := sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hr.le hu hn.ne'))
  have he : determinant n m t / determinant n m 0 =
      1 + r^n * symbol t / (1-r^n)^2 := by
    rw [← mul_div_mul_left _ _ (pow_pos hr n).ne', winding hn hm, winding hn hm 0,
      show symbol 0 = 0 by simp [symbol], mul_zero, add_zero, add_div, div_self hk.ne']
  have hp := mul_nonneg (pow_pos hr n).le (symbol_bounds t).1
  have h := div_nonneg hp hk.le
  dsimp only
  rw [he]
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  apply (Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r^n * symbol t / (1-r^n)^2)).trans
  rw [add_sub_cancel_left, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (symbol_bounds t).2 (pow_pos hr n).le) hk.le

lemma reduced_bounds (hn : 0 < n) {t : ℝ} (ht : |t| ≤ 1/2) :
    1 - t^2 ≤ reduced n t / reduced n 0 ∧ reduced n t / reduced n 0 ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let z := ∑ j ∈ range n, phase (t/n)^j
  have hhigh : ‖z‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_pow, phase, Complex.norm_exp_ofReal_mul_I]
    simp
  have hlow : n * (1 - t^2/2) ≤ ‖z‖ := by
    apply le_trans _ (Complex.re_le_norm z)
    unfold z
    rw [Complex.re_sum, show n * (1 - t^2/2) = ∑ _j ∈ range n, (1 - t^2/2) by simp; ring]
    apply sum_le_sum
    intro j hj
    have hj' : (j:ℝ) < n := by exact_mod_cast mem_range.mp hj
    rw [phase_pow, phase, Complex.exp_ofReal_mul_I_re]
    have hq : j / (n:ℝ) ≤ 1 := (div_le_one hn').mpr hj'.le
    have hv : |t/n*j| ≤ |t| := by
      rw [div_mul_eq_mul_div, mul_div_assoc, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ j / (n:ℝ))]
      exact mul_le_of_le_one_right (abs_nonneg _) hq
    exact le_trans (by linarith [sq_le_sq.mpr hv]) Real.one_sub_sq_div_two_le_cos
  rw [reduced_zero hn, reduced_eq hn]
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hn')]
    have he : t^2 ≤ (1/2:ℝ)^2 := sq_le_sq.mpr (by simpa using ht)
    have hl := pow_le_pow_left₀ (mul_nonneg hn'.le
      (show 0 ≤ 1 - t^2/2 by linarith)) hlow 2
    exact le_trans (by nlinarith [sq_nonneg ((n:ℝ)*t^2)]) hl
  · rw [div_le_one (sq_pos_of_pos hn')]
    exact pow_le_pow_left₀ (norm_nonneg _) hhigh 2

theorem log_reduced (hn : 0 < n) {t : ℝ} (ht : |t| ≤ 1/2) :
    |Real.log (reduced n t / reduced n 0)| ≤ 2 * t^2 := by
  obtain ⟨hl,hu⟩ := reduced_bounds hn ht
  have he : t^2 ≤ (1/2:ℝ)^2 := sq_le_sq.mpr (by simpa using ht)
  let a := reduced n t / reduced n 0
  have ha : 1/2 ≤ a := by dsimp [a]; linarith
  have hp : 0 < a := by linarith
  rw [abs_of_nonpos (Real.log_nonpos hp.le hu), ← Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  change 1 - t^2 ≤ a at hl
  nlinarith

end Mettapedia.Analysis.CircleDeterminant
