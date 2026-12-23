import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detecting an isolated pair from thermal traces

The heat weights start with 1 and b. The rest are indexed by any type,
and may include b with arbitrary multiplicity. A bound on the reciprocal
purity and one small signed trace force a simple second weight and opposite
signs. They also give an exponential error estimate for recovering the
splitting from longer traces.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.Analysis.ThermalDoublet

variable {ι : Type*} {x w : ι → ℝ} {b s : ℝ}

/-- The first sign is positive. Only the second has to be a sign.
The remaining coefficients may fill the whole interval from -1 to 1. -/
def twisted (b s : ℝ) (x w : ι → ℝ) (n : ℕ) :=
  1 + s * b ^ n + ∑' i, w i * x i ^ n

private theorem abs_tail {R : ℝ} (hx : Summable x) (hp : ∀ i, 0 ≤ x i)
    (hu : ∀ i, x i ≤ R) (hw : ∀ i, |w i| ≤ 1) (n : ℕ) :
    |∑' i, w i * x i ^ (n + 1)| ≤ R ^ n * ∑' i, x i := by
  have h (i) : ‖w i * x i ^ (n + 1)‖ ≤ R ^ n * x i := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hp i) _), pow_succ]
    exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (hp i) _) (hp i)) (hw i)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp i) (hu i) _) (hp i))
  have hs := hx.mul_left (R ^ n)
  have he := hs.of_nonneg_of_le (fun i => norm_nonneg _) h
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm he).trans (he.tsum_le_tsum h hs)

/-- A finite precision criterion isolating two states. -/
theorem isolate (hb : b ∈ Set.Icc (0 : ℝ) 1) (hs : s = -1 ∨ s = 1)
    (hx : Summable x) (hp : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ b) (hw : ∀ i, |w i| ≤ 1)
    (hpurity : (1+b+∑' i, x i)^2 ≤ 2.01 * (1+b^2+∑' i, x i ^ 2))
    (hseam : twisted b s x w 1 ≤ 0.01) :
    0.96 ≤ b ∧ (∑' i, x i) ≤ 0.05 ∧ s = -1 := by
  have h2 (i) : x i ^ 2 ≤ b * x i := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hu i) (hp i)
  have hsq := ((hx.mul_left b).of_nonneg_of_le (fun i => sq_nonneg (x i)) h2).tsum_le_tsum
    h2 (hx.mul_left b)
  rw [tsum_mul_left] at hsq
  have hl := abs_tail hx hp hu hw 0
  rw [pow_zero, one_mul] at hl
  have hlo := (abs_le.mp hl).1
  unfold twisted at hseam
  have hsign : -b ≤ s * b := by
    rcases hs with rfl|rfl <;> linarith [hb.1]
  rw [pow_one] at hseam
  have hlow : 1.99 ≤ 1 + b + ∑' i, x i := by linarith only [hlo, hsign, hseam]
  have hsum : 0 ≤ ∑' i, x i := tsum_nonneg hp
  have htop : 1 + b + (∑' i, x i) ≤ 2.01 := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num) hlow)
    nlinarith only [hpurity, hsq, mul_nonneg (sub_nonneg.mpr hb.2) (add_nonneg hb.1 hsum)]
  have hbig : 0.96 ≤ b := by
    nlinarith only [hpurity, hsq, pow_le_pow_left₀ (by norm_num) hlow 2,
      mul_le_mul_of_nonneg_left htop hb.1]
  refine ⟨hbig, by linarith, hs.resolve_right ?_⟩
  intro e
  rw [e] at hseam
  linarith only [hseam, hlo, htop, hbig]

/-- The gap in units of one observation period obeys both bounds at
every longer integer period, with no counting hypothesis on the tail. -/
theorem gap (hb : b ∈ Set.Icc (0 : ℝ) 1) (hs : s = -1 ∨ s = 1)
    (hx : Summable x) (hp : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ b) (hw : ∀ i, |w i| ≤ 1)
    (hpurity : (1+b+∑' i, x i)^2 ≤ 2.01 * (1+b^2+∑' i, x i ^ 2))
    (hseam : twisted b s x w 1 ≤ 0.01) (d : ℕ) (hd : 0 < d) :
    |twisted b s x w d - (1 - b ^ d)| ≤ 0.05 ^ d ∧
    twisted b s x w d - 0.05 ^ d ≤ d * (-Real.log b) ∧
    0.96 * (-Real.log b) ≤ twisted b s x w d + 0.05 ^ d := by
  obtain ⟨hl, ht, rfl⟩ := isolate hb hs hx hp hu hw hpurity hseam
  have hp' : 0 < b := lt_of_lt_of_le (by norm_num) hl
  have he : |twisted b (-1) x w d - (1 - b ^ d)| ≤ 0.05 ^ d := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hmax (i) : x i ≤ 0.05 := (hx.le_tsum i (fun j _ => hp j)).trans ht
    have hh := abs_tail hx hp hmax hw n
    unfold twisted
    rw [neg_one_mul, ← sub_eq_add_neg, add_sub_cancel_left, pow_succ (0.05 : ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  obtain ⟨hm,hu'⟩ := abs_le.mp he
  refine ⟨he, ?_, ?_⟩
  · have H := Real.log_le_sub_one_of_pos (pow_pos hp' d)
    rw [Real.log_pow] at H
    linarith only [H, hu']
  · have H := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp') hp'.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hp'.ne'] at H
    have hpow : b ^ d ≤ b := by
      simpa using pow_le_pow_of_le_one hp'.le hb.2 (show 1 ≤ d from hd)
    linarith only [H, hm, hpow, mul_le_mul_of_nonpos_right hl (Real.log_nonpos hp'.le hb.2)]

end Mettapedia.Analysis.ThermalDoublet
