import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Entropy control by collision probability and a half moment

A concentrated probability distribution can have large entropy.
Charge the log of its half moment only against the probability
that two independent draws differ. The auxiliary real parameter
trades a linear cost in this probability for an additive error.
The estimates apply to arbitrary summable families.
-/

noncomputable section
set_option autoImplicit false

open Real

namespace Mettapedia.ProbabilityTheory.PowerEntropy

variable {ι : Type*} {p : ι → ℝ} {N P h C : ℝ}

private theorem slot {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hN : 0 < N) (M : ℝ) :
    -(x * log x) ≤ (1 + 2 * M + 2 * log N) * (x - x^2) +
      (2 * exp (-1 - M) / N) * √x := by
  rcases hx.eq_or_lt with he|ha
  · simp [← he]
  have hb : -(x * log x) ≤ 1 - x := by
    have hu := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ha) hx
    rw [mul_sub, mul_one, mul_inv_cancel₀ ha.ne'] at hu
    linarith
  have hc : -(x * log x) ≤ (2 * M + 2 * log N) * x +
      (2 * exp (-1 - M) / N) * √x := by
    have ht := log_le_sub_one_of_pos
      (show 0 < (exp (-1 - M) / N) / √x by positivity)
    rw [log_div (by positivity) (by positivity), log_sqrt hx,
      log_div (exp_pos _).ne' hN.ne', log_exp] at ht
    have hu := mul_le_mul_of_nonneg_right ht hx
    rw [sub_mul _ 1, show exp (-1 - M) / N / √x * x = exp (-1 - M) / N * √x by
      conv_lhs => arg 2; rw [← sq_sqrt hx]
      have hs := sqrt_pos.2 ha
      field_simp] at hu
    rw [mul_div_assoc]; linarith
  have hp : 0 ≤ x * ((2 * exp (-1 - M) / N) * √x) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hb hx,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hx'),hp]

private theorem sqroot_pos (hw : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hn : HasSum (fun i => √(p i)) N) : 0 < N := by
  refine lt_of_lt_of_le zero_lt_one (hasSum_le (fun i => ?_) hp hn)
  have ht := (hp.summable.le_tsum i (fun j _ => hw j)).trans_eq hp.tsum_eq
  exact (le_sqrt (hw i) (hw i)).2 (by nlinarith [hw i])

theorem entropy (hw : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hn : HasSum (fun i => √(p i)) N) (hs : HasSum (fun i => p i ^ 2) P) (M : ℝ) :
    Summable (fun i => -(p i * log (p i))) ∧
    ∑' i, -(p i * log (p i)) ≤
      (1 + 2 * M + 2 * log N) * (1 - P) + 2 * exp (-1 - M) := by
  have hN := sqroot_pos hw hp hn
  have hq := ((hp.sub hs).mul_left (1 + 2 * M + 2 * log N)).add
    (hn.mul_left (2 * exp (-1 - M) / N))
  rw [div_mul_cancel₀ _ hN.ne'] at hq
  have hl (i) := (hp.summable.le_tsum i (fun j _ => hw j)).trans_eq hp.tsum_eq
  have hu (i) := slot (hw i) (hl i) hN M
  have ht : Summable (fun i => -(p i * log (p i))) :=
    Summable.of_nonneg_of_le
      (fun i => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i)
        (log_nonpos (hw i) (hl i)))) hu hq.summable
  exact ⟨ht, hasSum_le hu ht.hasSum hq⟩


/-- The order greater than one can be arbitrarily close to one. -/
theorem power_entropy (hw : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (ht : Summable (fun i => -(p i * log (p i))))
    (hh : 0 < h) (hc : 0 < C) (hq : HasSum (fun i => p i ^ (1+h)) C) :
    -log C ≤ h * ∑' i, -(p i * log (p i)) := by
  have hu := (hp.mul_left (-log C)).sub (ht.hasSum.mul_left h)
  have hv := (hq.div_const C).sub hp
  rw [div_self hc.ne', sub_self] at hv
  suffices hh' : -log C * 1 - h * ∑' i, -(p i * log (p i)) ≤ 0 by linarith
  refine hasSum_le (fun i => ?_) hu hv
  rcases (hw i).eq_or_lt with he|ha
  · rw [← he, zero_rpow (by positivity : 1 + h ≠ 0)]
    simp
  have hr := Real.rpow_pos_of_pos ha h
  have hx := log_le_sub_one_of_pos (div_pos hr hc)
  rw [log_div hr.ne' hc.ne', log_rpow ha] at hx
  have hy := mul_le_mul_of_nonneg_left hx ha.le
  rw [mul_sub _ _ 1, mul_one, ← mul_div_assoc] at hy
  rw [rpow_add ha, rpow_one]
  linarith

theorem power_bound (hw : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hn : HasSum (fun i => √(p i)) N) (hs : HasSum (fun i => p i ^ 2) P)
    (hh : 0 < h) (hc : 0 < C) (hq : HasSum (fun i => p i ^ (1+h)) C) (M : ℝ) :
    -log C ≤ h * ((1 + 2*M + 2*log N)*(1-P) + 2*exp (-1-M)) := by
  obtain ⟨ht,hu⟩ := entropy hw hp hn hs M
  exact (power_entropy hw hp ht hh hc hq).trans (mul_le_mul_of_nonneg_left hu hh.le)

theorem power_eight (hw : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hn : HasSum (fun i => √(p i)) N) (hs : HasSum (fun i => p i ^ 2) P)
    (hh : 0 < h) (hc : 0 < C) (hq : HasSum (fun i => p i ^ (1+h)) C) :
    -log C ≤ h * ((17 + 2*log N)*(1-P) + 1/4000) := by
  refine (power_bound hw hp hn hs hh hc hq 8).trans (mul_le_mul_of_nonneg_left ?_ hh.le)
  norm_num
  have ht := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 9
  rw [← exp_nat_mul] at ht
  norm_num at ht
  have hb : (8000 : ℝ) ≤ exp 9 := by linarith
  have hd : 2 * exp (-9) ≤ 1 / 4000 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  linarith

end Mettapedia.ProbabilityTheory.PowerEntropy
