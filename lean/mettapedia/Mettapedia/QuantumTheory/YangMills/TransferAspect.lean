import Mettapedia.QuantumTheory.YangMills.TransferRankLimit

/-!
# A single comparison of two tori with the same four-volume

At fixed cube side x, compare the cost of stretching the first period
sixteen times with that of doubling every period. A common bulk
subtraction cancels. An eventual one-sided logarithmic estimate for
this ratio starts the exponential band argument.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

variable {ι : Type*} {Z : Boxes} {E : Energy ι}

private lemma fourth_log {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    4*(log y - log x) ≤ (y/x)^4 - 1 := by
  have hy := hx.trans_le hxy
  have hh := log_le_sub_one_of_pos (by positivity : 0 < (y/x)^4)
  rwa [log_pow,log_div hy.ne' hx.ne', show (↑(4:ℕ):ℝ) = 4 by norm_num] at hh

private lemma exp_step {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) : exp a ≤ 1+2*a := by
  have hh := add_one_le_exp (-a)
  rw [exp_neg,le_inv_comm₀ (by linarith) (exp_pos _)] at hh
  refine hh.trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

namespace Law

variable (h : Law Z E) {a : ℝ}
include h

theorem fourth_small (ha : 0 < a) (ha' : a < 1/4)
    (hu : ∀ᶠ x in atTop, log (Z (4*x) x x x) - log (diagonal Z x) ≤ 3*(a/log x)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, Z (4*x) x x x - diagonal Z x ≤ ε := by
  have hp : ∀ᶠ x in atTop, 0 < diagonal Z x :=
    (eventually_gt_atTop 0).mono fun _ hx => zero_lt_one.trans_le (h.one hx)
  obtain ⟨s,hs⟩ := eventually_atTop.1 (hu.and (eventually_gt_atTop 1))
  have hg : ∀ᶠ x in atTop, ∀ y, x ≤ y →
      log (diagonal Z y) - log (diagonal Z x) ≤ ((y/x)^4 - 1)*(a/log x) := by
    filter_upwards [eventually_ge_atTop s] with x hx y hy
    have hx' := zero_lt_one.trans (hs x hx).2
    have ht (t) (ht : t ∈ Ico x y) :
        logBox Z (4*t) t t t - diagonal (logBox Z) t ≤ (4-1)*(a/log x) := by
      have hh := (hs t (hx.trans ht.1)).1
      rw [show (4:ℝ)-1=3 by norm_num]
      exact hh.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left ha.le (log_pos (hs x hx).2)
          (log_le_log hx' ht.1)) (by norm_num))
    refine (h.convex_log.growth hx' hy (by norm_num) ht).trans ?_
    have hl := log_pos (hs x hx).2
    exact le_trans (le_of_eq (by ring : 4*(a/log x)*(log y-log x)=4*(log y-log x)*(a/log x)))
      (mul_le_mul_of_nonneg_right (fourth_log hx' hy) (by positivity))
  have hn := sublog ha ha' hp hg
  intro ε hε
  have h₀ : Tendsto (fun x => a / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  filter_upwards [hu,hp,eventually_gt_atTop 1,h₀.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/6)),hn.eventually
    (gt_mem_nhds (by positivity : 0 < ε/(6*a)))] with x he hp' hx h₁ h₂
  have hl := log_pos hx
  have hx' := zero_lt_one.trans hx
  have hc : a/log x < 1/6 := h₁
  have hd : diagonal Z x / log x < ε / (6*a) := h₂
  rw [← log_div (h.pos (by positivity : 0 < 4*x) hx' hx' hx').ne' hp'.ne',
    log_le_iff_le_exp (div_pos (h.pos (by positivity) hx' hx' hx') hp')] at he
  have hh := (div_le_iff₀ hp').1 (he.trans (exp_step (by positivity) (by linarith)))
  have hb : (a/log x)*diagonal Z x = diagonal Z x / log x * a := by ring
  linarith only [hh,hb,(lt_div_iff₀ (by positivity)).mp hd]

/-- The factor 4/5 bounds the action of the future-interval comparison
on a quadratic majorant. The displaced term retains its sign. -/
theorem equal_volume_fourth (ha : 0 < a)
    {C : ℝ} (hc : 0 < C)
    (hb : ∀ᶠ x in atTop, log (diagonal Z x) ≤ C*x^2)
    (hg : ∀ᶠ x in atTop, log (Z (16*x) x x x) - log (diagonal Z (2*x)) ≤
      (15-4*log 2)*(a/log x)) :
    ∀ᶠ x in atTop, log (Z (4*x) x x x) - log (diagonal Z x) ≤ 3*(a/log x) := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 (hb.and (hg.and (eventually_gt_atTop 1)))
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have ih (n : ℕ) (x : ℝ) (hx : s ≤ x) :
      log (diagonal Z (2*x)) - log (diagonal Z x) ≤
        4*log 2*(a/log x) + (4/5)^n * (4*C)*x^2 := by
    induction n generalizing x with
    | zero =>
      have hx' := zero_lt_one.trans (hs x hx).2.2
      have hx'' := log_pos (hs x hx).2.2
      have ht := (hs (2*x) (hx.trans (by linarith))).1
      linarith only [ht,log_nonneg (h.one hx'),show 0 ≤ 4*log 2*(a/log x) by positivity]
    | succ n ih =>
      have hx' := zero_lt_one.trans (hs x hx).2.2
      have hx'' := log_pos (hs x hx).2.2
      let D := (4/5:ℝ)^n * (4*C)
      have hd : 0 < D := by unfold D; positivity
      have he (t) (ht : t ∈ Ico x (2*x)) :
          logBox Z (16*t) t t t - diagonal (logBox Z) t ≤
            (16-1) * (a/log x+D*(2*x)^2/15) := by
        have hxt := hx.trans ht.1
        have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha.le hx''
          (log_le_log hx' ht.1)) (by norm_num : (0:ℝ) ≤ 15)
        have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (hx'.trans_le ht.1).le ht.2.le 2) hd.le
        have h₃ := ih t hxt
        change _ ≤ 4*log 2*(a/log t) + D*t^2 at h₃
        unfold diagonal logBox
        have h₄ := (hs t hxt).2.1
        unfold diagonal at h₃ h₄
        linarith only [h₁,h₂,h₃,h₄]
      have h₀ := h.convex_log.growth hx' (by linarith) (by norm_num) he
      rw [log_mul (by norm_num) hx'.ne',add_sub_cancel_right] at h₀
      change log (diagonal Z (2*x)) - log (diagonal Z x) ≤ _ at h₀
      rw [pow_succ]
      change _ ≤ 4*log 2*(a/log x)+(4/5:ℝ)^n*(4/5)*(4*C)*x^2
      have ht : log 2 * (D*x^2) ≤ 3/4 * (D*x^2) :=
        mul_le_mul_of_nonneg_right (by linarith only [log_two_lt_d9]) (by positivity)
      unfold D at ht h₀
      linarith only [ht,h₀]
  filter_upwards [eventually_ge_atTop s] with x hx
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
  have he : log (diagonal Z (2*x)) - log (diagonal Z x) ≤ 4*log 2*(a/log x) := by
    have hh := ge_of_tendsto' (((ht.mul_const (4*C)).mul_const (x^2)).const_add
      (4*log 2*(a/log x))) (fun n => ih n x hx)
    simpa using hh
  have hx' := zero_lt_one.trans (hs x hx).2.2
  have h₁ := (h.convex_log.cut _ _ _ hx' hx' hx').secant_mono (a := x) (x := 4*x) (y := 16*x)
    hx' (show 0 < 4*x by positivity) (show 0 < 16*x by positivity)
    (by linarith) (by linarith) (by linarith)
  rw [div_le_div_iff₀ (by linarith : 0 < 4*x-x) (by linarith : 0 < 16*x-x)] at h₁
  have h₂ : 5 * (log (Z (4*x) x x x) - log (diagonal Z x)) ≤
      log (Z (16*x) x x x) - log (diagonal Z x) := by
    apply le_of_mul_le_mul_left _ hx'
    unfold logBox at h₁
    unfold diagonal
    linarith only [h₁]
  linarith only [h₂,he,(hs x hx).2.1]

/-- The gap and the size of the low band are both uniform in the side.
The assumptions concern two shapes of equal volume and an upper bound
on the growth of the log trace on cubes. -/
theorem equal_volume_gap (ha : 0 < a) (ha' : a < 1/4)
    {C : ℝ} (hc : 0 < C)
    (hb : ∀ᶠ x in atTop, log (diagonal Z x) ≤ C*x^2)
    (hg : ∀ᶠ x in atTop, log (Z (16*x) x x x) - log (diagonal Z (2*x)) ≤
      (15-4*log 2)*(a/log x)) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ B : Set ι, B.Finite ∧ B.ncard = N ∧
        (∀ i ∈ B, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ B, log 2 / (2*s) ≤ E t t t i) := by
  obtain ⟨N,s,hN,hs,hu⟩ :=
    h.enter_fourth (h.fourth_small ha ha' (h.equal_volume_fourth ha hc hb hg))
  refine ⟨N,s,hN,hs,?_⟩
  intro t ht
  have ht' := hs.trans_le ht
  exact spectral_gap h.spectral hs hu ht (E t t t)
    (fun _ _ => h.cut _ _ _ _ (by positivity) ht' ht' ht')

end Law

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
