import Mettapedia.QuantumTheory.YangMills.CouplingDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From a running coupling to a physical scale

A change of the kinetic coefficient by −d + χ/B per group of integrations
produces a logarithmic correction to the group count. We give bounds uniform
in the entire length of the trajectory. The error can include feedback
from a stable interaction, contracted each step and forced at order 1/B.

The drift and stability inequalities are hypotheses. Establishing them for
an integration scheme requires estimates on its generated laws.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift

open Finset Real

variable {a M d x y σ q E : ℝ} {B U : ℕ → ℝ} {n : ℕ}

/-- The two tangent estimates for a logarithm bracket one step by a
telescoping reciprocal difference. -/
theorem log_cost (hy : 0 < y) (hle : y ≤ x) :
    |log x - log y - (x - y) / x| ≤ (x - y) * (1 / y - 1 / x) := by
  have hx := hy.trans_le hle
  have h₁ := log_le_sub_one_of_pos (div_pos hy hx)
  have h₂ := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne'] at h₁
  rw [log_div hx.ne' hy.ne'] at h₂
  rw [abs_of_nonneg (show 0 ≤ log x - log y - (x - y) / x by
    rw [sub_div, div_self hx.ne']; linarith)]
  rw [show (x - y) * (1 / y - 1 / x) = x / y - 1 - (x - y) / x by field_simp]
  linarith

theorem power_cost (ha : 0 < a) (hs : 0 < σ) (hy : 0 < y) (h : a ≤ x - y) :
    1 / (x * x ^ σ) ≤ (1 / y ^ σ - 1 / x ^ σ) / (σ * a) := by
  have hx : 0 < x := by linarith
  have h₁ := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h₁
  have h₂ : σ * (a / x) ≤ (x / y) ^ σ - 1 := by
    have hh : a / x ≤ log (x / y) := by
      rw [log_div hx.ne' hy.ne']
      calc
        _ ≤ (x - y) / x := by gcongr
        _ ≤ _ := by rw [sub_div, div_self hx.ne']; linarith
    have h₃ := add_one_le_exp (log (x / y) * σ)
    rw [rpow_def_of_pos (div_pos hx hy)]
    linarith [mul_le_mul_of_nonneg_right hh hs.le]
  rw [div_rpow hx.le hy.le] at h₂
  have hxp := rpow_pos_of_pos hx σ
  have hyp := rpow_pos_of_pos hy σ
  rw [le_div_iff₀ (by positivity)]
  convert (div_le_div_of_nonneg_right h₂ hxp.le) using 1 <;> field_simp

/-- Summable even through an unbounded number of steps with the same
positive lower decrement. -/
theorem power_sum (ha : 0 < a) (hs : 0 < σ)
    (hp : ∀ i ≤ n, 0 < B i) (h : ∀ i < n, a ≤ B i - B (i+1)) :
    ∑ i ∈ range n, 1 / (B i * B i ^ σ) ≤ 1 / (B n ^ σ) / (σ * a) := by
  calc
    _ ≤ ∑ i ∈ range n, (1 / B (i+1) ^ σ - 1 / B i ^ σ) / (σ * a) := by
      exact sum_le_sum fun i hi => power_cost ha hs (hp _ (mem_range.mp hi)) (h _ (mem_range.mp hi))
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv _ (σ * a)]
      rw [← sum_mul, sum_range_sub (fun i => 1 / B i ^ σ), ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by have := hp 0 (Nat.zero_le n); positivity))
        (by positivity)

/-- Sum of the error after scaling it by the reciprocal running coupling. -/
theorem square_sum (ha : 0 < a)
    (hp : ∀ i ≤ n, 0 < B i) (h : ∀ i < n, a ≤ B i - B (i+1)) :
    ∑ i ∈ range n, 1 / (B i * B i) ≤ 1 / B n / a := by
  simpa only [Real.rpow_one, one_mul] using power_sum ha zero_lt_one hp h

private theorem geometric (n : ℕ) (hq : 0 ≤ q) (hl : q < 1) :
    ∑ i ∈ range n, q ^ i ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [geom_sum_mul q n, pow_nonneg hq n]

/-- Feedback from a stable variable need not itself form a summable
sequence. Its contribution to the drift is summable. The rate can be
arbitrarily close to one, with no smallness condition linking the contraction
and the largest step size. -/
theorem feedback_sum {D : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hl : q < 1)
    (hE : 0 ≤ E) (hp : ∀ i ≤ n, 1 ≤ B i) (h : ∀ i < n, a ≤ B i - B (i+1))
    (hU : ∀ i ≤ n, U i ≤ D) (hne : 0 ≤ U n)
    (hc : ∀ i < n, U (i+1) ≤ q * U i + E * (q ^ i + 1 / B i)) :
    ∑ i ∈ range n, U i / B i ≤
      (E * (1 / (1 - q) + 1 / B n / a) + D / B n) / (1 - q) := by
  have hp' (i) (hi : i ≤ n) := zero_lt_one.trans_le (hp i hi)
  have he (i) (hi : i < n) :
      (1-q) * (U i / B i) ≤ E * (q^i + 1 / (B i * B i)) +
        ((D - U (i+1)) / B (i+1) - (D - U i) / B i) := by
    have hu := hp' i hi.le
    have hv := hp' (i+1) hi
    have hb : B (i+1) ≤ B i := by linarith [h i hi]
    have hx : (D - U (i+1)) / B i ≤ (D - U (i+1)) / B (i+1) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (hU (i+1) hi)) hv hb
    have hg : q ^ i / B i ≤ q ^ i :=
      div_le_self (by positivity) (hp _ hi.le)
    have ht := div_le_div_of_nonneg_right (hc i hi) hu.le
    have hq' := mul_le_mul_of_nonneg_left hg hE
    rw [sub_div, sub_div] at hx
    rw [sub_div, sub_div]
    simp only [div_eq_mul_inv, mul_inv_rev] at ht hx hq' ⊢
    linarith
  rw [le_div_iff₀ (by linarith), mul_comm, mul_sum]
  refine le_trans (sum_le_sum fun i hi => he i (mem_range.mp hi)) ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
    sum_range_sub (fun i => (D - U i) / B i)]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (geometric n hq hl) (square_sum ha hp' h)) hE) ?_
  exact (sub_le_self _ (div_nonneg (sub_nonneg.mpr (hU _ (Nat.zero_le n)))
    (hp' _ (Nat.zero_le n)).le)).trans
      (div_le_div_of_nonneg_right (sub_le_self D hne) (hp' _ le_rfl).le)

/-- Charge the error in using the logarithm to two summable
differences, one for errors of the drift and one for the curvature of log. -/
theorem scale_step (χ : ℝ) (hd : 0 < d) (ha : 0 < a) (hy : 1 ≤ y)
    (h : a ≤ x - y) (hu : x - y ≤ M) :
    |d - (x-y) - χ / d * (log x - log y)| ≤
    (1 + |χ / d|) * |x-y-d+χ/x| +
      |χ / d| * (M + |χ| / a) * (1 / y - 1 / x) := by
  have hxy : y ≤ x := by linarith
  have h1 := hy.trans hxy
  have h2 := zero_lt_one.trans_le hy
  have h3 := zero_lt_one.trans_le h1
  have h4 : 0 ≤ 1 / y - 1 / x :=
    sub_nonneg.mpr (one_div_le_one_div_of_le h2 hxy)
  let e := x-y-d+χ/x
  have herr : |e/x| ≤ |e| := by
    rw [abs_div, abs_of_pos h3]
    exact div_le_self (abs_nonneg _) h1
  have hpow : |χ/(x*x)| ≤ |χ| / a * (1 / y - 1 / x) := by
    have hc := power_cost ha zero_lt_one h2 h
    rw [Real.rpow_one, Real.rpow_one, one_mul] at hc
    rw [abs_div, abs_of_pos (mul_pos h3 h3)]
    calc
      _ = |χ| * (1 / (x * x)) := by ring
      _ ≤ |χ| * ((1 / y - 1 / x) / a) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = _ := by ring
  have hh : |log x - log y - d / x| ≤
      |e| + (M + |χ| / a) * (1 / y - 1 / x) := by
    have hlog := (log_cost h2 hxy).trans (mul_le_mul_of_nonneg_right hu h4)
    rw [show log x - log y - d / x =
      (log x - log y - (x-y)/x) + (e/x - χ/(x*x)) by unfold e; field_simp; ring]
    refine le_trans (abs_add_le _ _) ?_
    have he := (abs_sub _ _).trans (add_le_add herr hpow)
    linarith
  rw [show d - (x-y) - χ / d * (log x - log y) =
      -e - χ/d * (log x - log y - d/x) by unfold e; field_simp; ring]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_neg, abs_mul]
  change _ ≤ (1 + |χ/d|) * |e| + _
  linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (χ/d))]

/-- Integrated flow. A bounded total drift residual implies bounded error
in the logarithm of the scale. -/
theorem scale_of_sum (χ : ℝ) (hd : 0 < d) (ha : 0 < a) (hM : 0 ≤ M)
    (hp : ∀ i ≤ n, 1 ≤ B i) (h : ∀ i < n, a ≤ B i - B (i+1))
    (hu : ∀ i < n, B i - B (i+1) ≤ M)
    (hs : ∑ i ∈ range n, |B i - B (i+1) - d + χ / B i| ≤ E) :
    |n * d - (B 0 - B n) - χ / d * log (B 0 / B n)| ≤
      (1 + |χ/d|) * E + |χ/d| * (M + |χ| / a) * (1 / B n) := by
  have h0 := zero_lt_one.trans_le (hp _ (Nat.zero_le n))
  have hn := zero_lt_one.trans_le (hp _ le_rfl)
  rw [log_div h0.ne' hn.ne']
  let c i := d - (B i-B (i+1)) - χ/d * (log (B i) - log (B (i+1)))
  have ht : ∑ i ∈ range n, c i = n * d - (B 0-B n) - χ/d * (log (B 0)-log (B n)) := by
    simp only [c, sum_sub_distrib, ← mul_sum]
    simp only [← sum_sub_distrib (f := B), ← sum_sub_distrib (f := fun i => log (B i))]
    rw [sum_range_sub' B, sum_range_sub' (fun i => log (B i)), sum_const, card_range, nsmul_eq_mul]
  rw [← ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun i hi => scale_step χ hd ha
    (hp (i+1) (mem_range.mp hi)) (h i (mem_range.mp hi)) (hu i (mem_range.mp hi))) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub (fun i => 1 / B i)]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

/-- The running scale with transient errors, an arbitrary extra power
σ > 0 of decay, and feedback from a stable variable U. For a block of
side b, multiplication by log b / d gives the estimate for log (b^n).
The right side stays bounded independently of n and B 0. -/
theorem scale_with_feedback {D L : ℝ} (χ : ℝ) (hd : 0 < d) (ha : 0 < a) (hM : 0 ≤ M)
    (hs : 0 < σ) (hq : 0 ≤ q) (hl : q < 1) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hp : ∀ i ≤ n, 1 ≤ B i) (h : ∀ i < n, a ≤ B i - B (i+1))
    (hu : ∀ i < n, B i - B (i+1) ≤ M)
    (hU : ∀ i ≤ n, U i ≤ D) (hne : 0 ≤ U n)
    (hc : ∀ i < n, U (i+1) ≤ q * U i + E * (q ^ i + 1 / B i))
    (hstep : ∀ i < n, |B i - B (i+1) - d + χ / B i| ≤
      E * (q ^ i + 1 / (B i * B i ^ σ)) + L * (U i / B i)) :
    |n * d - (B 0 - B n) - χ / d * log (B 0 / B n)| ≤
      (1 + |χ/d|) * (E * (1 / (1 - q) + 1 / B n ^ σ / (σ * a)) +
        L * ((E * (1 / (1 - q) + 1 / B n / a) + D / B n) / (1 - q))) +
      |χ/d| * (M + |χ| / a) * (1 / B n) := by
  refine scale_of_sum χ hd ha hM hp h hu ?_
  refine le_trans (sum_le_sum fun i hi => hstep i (mem_range.mp hi)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (geometric n hq hl)
    (power_sum ha hs (fun i hi => zero_lt_one.trans_le (hp i hi)) h)) hE)
    (mul_le_mul_of_nonneg_left (feedback_sum ha hq hl hE hp h hU hne hc) hL)

/-- Conversion of a proposed two-loop differential equation, with time
increasing toward the UV. The coefficient conventions separate the powers
of N. -/
theorem latticeCoupling_twoLoop (N b₀ b₁ : ℝ) {g : ℝ → ℝ} {s : ℝ}
    (hg : HasDerivAt g (-(b₀ * N * g s ^ 3) - b₁ * N ^ 2 * g s ^ 5) s)
    (hne : g s ≠ 0) :
    HasDerivAt (fun x => 2 * N / g x ^ 2)
      (4 * N ^ 2 * b₀ + 8 * N ^ 4 * b₁ / (2 * N / g s ^ 2)) s := by
  exact ((hasDerivAt_const s (2 * N)).fun_div (hg.fun_pow 2) (pow_ne_zero 2 hne)).congr_deriv
    (by push_cast; field_simp; ring)

/-- The reference coefficient of log β in log length if the inverse
temperature falls by the proposed two-loop drift. This checks only
the normalization, independently of any matching calculation. -/
theorem reference_log_coefficient {N w : ℝ} (hN : N ≠ 0) (hw : w ≠ 0) :
    let b₁ := 34 / (3 * (16 * π ^ 2) ^ 2)
    let d := 4 * N ^ 2 * oneLoopCoefficient * w
    let χ := -(8 * N ^ 4 * b₁ * w)
    χ * w / d ^ 2 = -51 / 121 := by
  dsimp only [oneLoopCoefficient]
  have := Real.pi_pos
  field_simp
  ring

end Mettapedia.QuantumTheory.YangMills.CouplingDrift
