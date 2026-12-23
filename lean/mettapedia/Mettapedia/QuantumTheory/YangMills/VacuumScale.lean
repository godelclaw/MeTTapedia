import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A logarithmic ground energy threshold

An increment of the logarithm on four-dimensional cubes costs at
most the added volume times the magnitude of the vacuum energy density.
A bound strictly below 1/4 on the logarithmically rescaled cost implies
an error tending to zero even in the partition function itself.
-/

set_option autoImplicit false
noncomputable section
open Real Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

private lemma fourth {r : ℝ} (hr : 1 ≤ r) :
    r^4 - 1 ≤ 4*r^4*log r := by
  have hr' := zero_lt_one.trans_le hr
  have hl := log_le_sub_one_of_pos (by positivity : 0 < (r^4)⁻¹)
  rw [log_inv,log_pow,inv_eq_one_div,le_sub_iff_add_le,le_div_iff₀ (by positivity)] at hl
  push_cast at hl
  linarith

private lemma twice_log {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ log x) (hx' : 0 < x) :
    log r / log x ≤ r * (log (log (r*x)) - log (log x)) := by
  have hr' := zero_lt_one.trans_le hr
  have hl := log_nonneg hr
  have h₁ := zero_lt_one.trans_le hx
  have h₂ : 0 < log (r*x) := by rw [log_mul hr'.ne' hx'.ne']; positivity
  have ha := log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [log_div h₁.ne' h₂.ne',le_sub_iff_add_le,le_div_iff₀ h₂] at ha
  have hb : log r ≤ log (r*x) * (log (log (r*x)) - log (log x)) := by
    linarith only [ha,log_mul hr'.ne' hx'.ne']
  have hc : log (r*x) ≤ r * log x := by
    rw [log_mul hr'.ne' hx'.ne']
    nlinarith [log_le_sub_one_of_pos hr']
  have hd := nonneg_of_mul_nonneg_right (hl.trans hb) h₂
  rw [div_le_iff₀ h₁]
  exact hb.trans ((mul_le_mul_of_nonneg_right hc hd).trans_eq (by ring))

private lemma global_step {f : ℝ → ℝ} {r x : ℝ} (hr : 1 < r) (hx : 0 < x)
    (h : ∀ u v, x ≤ u → u ≤ v → v ≤ r*u → f v ≤ f u) :
    ∀ v, x ≤ v → f v ≤ f x := by
  have hn (n : ℕ) : f (r^n*x) ≤ f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hp := le_mul_of_one_le_left hx.le (one_le_pow₀ hr.le (n := n))
      exact (h _ _ hp (le_mul_of_one_le_left (hx.le.trans hp) hr.le) le_rfl).trans ih
  intro v hv
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ((one_le_div hx).2 hv) hr
  have hu' := (div_lt_iff₀ hx).mp hu
  rw [pow_succ',mul_assoc] at hu'
  exact (h _ _ (le_mul_of_one_le_left hx.le (one_le_pow₀ hr.le))
    ((le_div_iff₀ hx).mp hl) hu'.le).trans (hn n)

private lemma exponent {a : ℝ} (ha : 0 < a) (ha' : a < 1/4) :
    ∃ r : ℝ, 1 < r ∧ 4*a*r^5 < 1 := by
  let r := exp (log (1/(4*a))/6)
  have hr : 1 < r := one_lt_exp_iff.2 (by
    have : 0 < log (1/(4*a)) := log_pos ((one_lt_div (by positivity : 0 < 4*a)).2 (by linarith))
    positivity)
  have hh : r^6 = 1/(4*a) := by
    unfold r
    rw [← exp_nat_mul]
    push_cast
    rw [show 6*(log (1/(4*a))/6)=log (1/(4*a)) by ring,exp_log (by positivity)]
  have he : 4*a*r^6 = 1 := by rw [hh]; field_simp
  refine ⟨r,hr,?_⟩
  have hl := mul_lt_mul_of_pos_left hr (show 0 < 4*a*r^5 by positivity)
  linarith


private lemma compare {a x y r : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hx' : 1 ≤ log x) (hy : x ≤ y) (hu : y ≤ r*x) :
    ((y/x)^4-1) * (a/log x) ≤ 4*a*r^5 * (log (log y) - log (log x)) := by
  have ht := (one_le_div hx).2 hy
  have hr := (div_le_iff₀ hx).2 hu
  have hl := zero_lt_one.trans_le hx'
  have he := twice_log ht hx' hx
  rw [div_mul_cancel₀ _ hx.ne'] at he
  have hd := nonneg_of_mul_nonneg_right ((div_nonneg (log_nonneg ht) hl.le).trans he)
    (zero_lt_one.trans_le ht)
  calc
    _ ≤ 4*(y/x)^4*log (y/x) * (a/log x) :=
      mul_le_mul_of_nonneg_right (fourth ht) (by positivity)
    _ = 4*a*(y/x)^4*(log (y/x)/log x) := by ring
    _ ≤ 4*a*(y/x)^4*(y/x * (log (log y) - log (log x))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 4*a*(y/x)^5*(log (log y)-log (log x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_lt_one.trans_le ht).le hr 5)
        (by positivity)) hd

/-- Only an eventual bound on log increments at larger sides is needed.
The coefficient threshold is the reciprocal of the dimension. -/
theorem sublog {Q : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha' : a < 1/4)
    (hp : ∀ᶠ y in atTop, 0 < Q y)
    (hh : ∀ᶠ x in atTop, ∀ y, x ≤ y →
      log (Q y) - log (Q x) ≤ ((y/x)^4 - 1) * (a/log x)) :
    Tendsto (fun y => Q y / log y) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := exponent ha ha'
  let p := 4*a*r^5
  let f := fun y => log (Q y) - p * log (log y)
  obtain ⟨x,hx⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0:ℝ)).and ((tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)).and (hp.and hh)))
  have ht : ∀ y, x ≤ y → f y ≤ f x := by
    refine global_step hr (hx x le_rfl).1 ?_
    intro u v hu hv huv
    obtain ⟨h₁,h₂,_,h₃⟩ := hx u hu
    have hc := (h₃ v hv).trans (compare ha h₁ h₂ hv huv)
    unfold f p
    linarith only [hc]
  have hs : Tendsto (fun y => exp (f x - (1-p)*log (log y))) atTop (𝓝 0) := by
    have h₀ : 0 < 1-p := sub_pos.mpr hr'
    have h₁ := tendsto_neg_atTop_atBot.comp
      ((tendsto_log_atTop.comp tendsto_log_atTop).const_mul_atTop h₀)
    simp only [sub_eq_add_neg]
    exact tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (f x) h₁)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · filter_upwards [eventually_ge_atTop x] with y hy
    exact div_nonneg (hx y hy).2.2.1.le (zero_le_one.trans (hx y hy).2.1)
  · filter_upwards [eventually_ge_atTop x] with y hy
    have hl := zero_lt_one.trans_le (hx y hy).2.1
    have hu := (hx y hy).2.2.1
    rw [← log_le_iff_le_exp (div_pos hu hl),log_div hu.ne' hl.ne']
    have hv := ht _ hy
    unfold f at hv ⊢
    linarith only [hv]

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
