import Mettapedia.QuantumTheory.YangMills.ThermalThinCut

/-!
# Detecting the vacuum band with two finite periods

Keep the two periods in ratio two. Subtract the vacuum at the
longer period. A geometric series controls this unknown subtraction
using only the same test at larger scales. Interpolate the third
period by squared-temperature convexity and recover the full
vacuum test, including the constant in its logarithmic threshold.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal

variable {p : Pressure} {x h a c : ℝ}

/-- Two equal finite periods with two infinite ones. -/
def plane (p : Pressure) (x : ℝ) := x^4 * p (1/x) (1/x) 0 0

/-- Pressure increment when a second finite period, half the first,
is introduced. In units of the fourth power of the longer period. -/
def excess (p : Pressure) (x : ℝ) :=
  x^4 * (p (2/x) (1/x) 0 0 - p (1/x) 0 0 0)

variable (hp : Regular p)
include hp

private lemma one_step (hx : 0 < x) (ht : excess p (2*x) ≤ c) :
    p (1/x) 0 0 0 - c/(15*x^4) ≤ p (1/(2*x)) 0 0 0 - c/(15*(2*x)^4) := by
  have hm := hp.mono (1/x) 0 0 0 (1/x) (1/(2*x)) 0 0 (by positivity)
    le_rfl le_rfl le_rfl le_rfl (by positivity) le_rfl le_rfl
  unfold excess at ht
  rw [show 2/(2*x) = 1/x by field_simp] at ht
  field_simp
  rw [mul_comm x 2]
  linarith only [ht, mul_le_mul_of_nonneg_left hm (show 0 ≤ x^4 by positivity)]

/-- A uniform upper bound on the differences at a point and its
doublings controls the one-period contribution with constant 1/15. -/
theorem one_axis_of_excess (hx : 1 < x) (hc : 0 < c)
    (ht : ∀ k : ℕ, excess p (2^k*x) ≤ c) :
    x^4 * p (1/x) 0 0 0 ≤ c/15 := by
  have hx' := zero_lt_one.trans hx
  have h₀ (k : ℕ) :
      p (1/x) 0 0 0 - c/(15*x^4) ≤ p (1/(2^k*x)) 0 0 0 - c/(15*(2^k*x)^4) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (2:ℝ) k, mul_assoc (2:ℝ) _ x]
      exact ih.trans (one_step hp (by positivity)
        (by rw [← mul_assoc, ← pow_succ']; exact ht _))
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)).atTop_mul_const hx'
  have hu : p (1/x) 0 0 0 - c/(15*x^4) ≤ 0 := by
    have lim := (((hl.const_div_atTop 1).pow 2).const_mul 3).mul_const (face p 1)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul] at lim
    apply ge_of_tendsto lim
    filter_upwards [hl.eventually (eventually_ge_atTop 1)] with k hk
    have hz : 0 < 2^k*x := by positivity
    refine (h₀ k).trans ((sub_le_self _ (by positivity)).trans ?_)
    exact (hp.mono _ _ _ _ _ _ _ _ (by positivity) le_rfl le_rfl le_rfl
        le_rfl (by positivity) (by positivity) le_rfl).trans
      (three_axes hp (show 0 ≤ 1/(2^k*x) by positivity) (by rwa [div_le_one hz]))
  have h := (le_div_iff₀ (by positivity : 0 < 15*x^4)).mp (sub_nonpos.mp hu)
  linarith only [h]

theorem plane_of_excess (hx : 1 < x) (hc : 0 < c)
    (ht : ∀ k : ℕ, excess p (2^k*x) ≤ c) :
    plane p x ≤ (19/60)*c := by
  have h₁ := one_axis_of_excess hp hx hc ht
  have h₂ : excess p x ≤ c := by simpa using ht 0
  have hx₀ := zero_lt_one.trans hx
  have hsq := (hp.square (1/x) 0 (by positivity) le_rfl).2
    (mem_Ici.mpr (sq_nonneg (2/x))) (mem_Ici.mpr le_rfl)
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  rw [show (1/4:ℝ) • (2/x)^2 + (3/4:ℝ) • (0:ℝ) = (1/x)^2 by
    simp only [smul_eq_mul]; ring] at hsq
  simp only [sqrt_sq (show 0 ≤ 1/x by positivity), sqrt_sq (show 0 ≤ 2/x by positivity),
    sqrt_zero, smul_eq_mul, hp.cycle 0 (1/x) 0] at hsq
  unfold excess at h₂
  unfold plane
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hsq (show 0 ≤ x^4 by positivity)]

private lemma axis_increment {b d u r : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hb' : b ≤ u) (hd' : d ≤ u) :
    r^2 * (p (u/r) b d 0 - p u u 0 0) ≤ p b d u 0 - p u u 0 0 := by
  have hr' := zero_lt_one.trans_le hr
  have hinv := (div_le_one (show 0 < r^2 by positivity)).mpr (one_le_pow₀ hr)
  have ht := (hp.square b d hb hd).2 (mem_Ici.mpr (sq_nonneg u)) (mem_Ici.mpr le_rfl)
    (show 0 ≤ 1/r^2 by positivity) (sub_nonneg.mpr hinv) (by ring)
  rw [show (1/r^2) • u^2 + (1-1/r^2) • (0:ℝ) = (u/r)^2 by
    simp only [smul_eq_mul, mul_zero, add_zero]; field_simp] at ht
  simp only [sqrt_sq hu, sqrt_sq (show 0 ≤ u/r by positivity),
    sqrt_zero, smul_eq_mul, hp.cycle 0 b d] at ht
  have hm := hp.mono b d 0 0 u u 0 0 hb hd le_rfl le_rfl hb' hd' le_rfl le_rfl
  rw [← hp.cycle u b d]
  field_simp at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ r^2 - 1 by nlinarith)]

/-- A simultaneous change of all three finite periods on the vacuum face. -/
theorem plane_increment {r : ℝ} (hx : 0 < x) (hr : 1 ≤ r) :
    r^2 * vacuum p (r*x) ≤ vacuum p x + (r^6-1) * plane p x := by
  have hr' := zero_lt_one.trans_le hr
  let u := 1/x
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' := div_nonneg hu hr'.le
  have hv := div_le_self hu hr
  have h₁ := axis_increment hp hu hr hu' hu' hv hv
  have h₂ := axis_increment hp hu hr hu' hu hv le_rfl
  have h₃ := axis_increment hp hu hr hu hu le_rfl le_rfl
  have ht : r^6 * (face p (u/r) - p u u 0 0) ≤ face p u - p u u 0 0 := by
    unfold face
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ r^4 by positivity),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg r),h₃]
  unfold vacuum plane
  rw [show 1/(r*x) = u/r by unfold u; field_simp]
  change r^2 * ((r*x)^4 * face p (u/r)) ≤ x^4 * face p u + (r^6-1)*(x^4 * p u u 0 0)
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ x^4 by positivity)]

private lemma grid_plane (hh : 0 < h) (ha : 0 < a)
    (test : ∀ᶠ n : ℕ in atTop, excess p (h*n) ≤ a / log (h*n)) :
    ∀ᶠ n : ℕ in atTop, plane p (h*n) ≤ (19/60*a) / log (h*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 test
  filter_upwards [eventually_ge_atTop N, (tendsto_natCast_atTop_atTop.const_mul_atTop hh).eventually
    (eventually_gt_atTop 1)] with n hn hx
  rw [mul_div_assoc]
  apply plane_of_excess hp hx (div_pos ha (log_pos hx))
  intro k
  have hn' := hN (2^k*n) (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  push_cast at hn'
  rw [show h * (2^k*n) = 2^k*(h*n) by ring] at hn'
  have hx' := zero_lt_one.trans hx
  exact hn'.trans (div_le_div_of_nonneg_left ha.le (log_pos hx)
    (log_le_log hx' (le_mul_of_one_le_left hx'.le (one_le_pow₀ (by norm_num)))))

private def geom (r : ℝ) := r^5 + r^4 + r^3 + r^2 + r + 1

omit hp in
private lemma step_limit (hh : 0 < h) {d : ℝ} (hd : 3*c < d) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ log (h*n) ∧
        c * geom (1+1/(n:ℝ)) * (1+1/(n:ℝ)) + d / log (h*n) ≤ 2*d := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := tendsto_log_atTop.comp (hn.const_mul_atTop hh)
  have hr : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (hn.const_div_atTop 1).const_add 1
  have hg := ((((show Continuous geom by unfold geom; fun_prop).tendsto _).comp
      hr).const_mul c |>.mul hr).add (ht.const_div_atTop d)
  have hx : c * geom 1 * 1 + 0 < 2 * d := by unfold geom; linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 1), hg.eventually (gt_mem_nhds hx)]
    with n h₁ h₂
  exact ⟨h₁,h₂.le⟩

private lemma advance {d k r : ℝ} (hx : 1 ≤ log x) (hx' : 0 < x)
    (hr : 1 < r) (hc : 0 < c) (hd : 0 < d) (hk : 0 ≤ k)
    (ht : plane p x ≤ c/log x)
    (hs : c * geom r * r + d / log x ≤ 2*d)
    (hi : vacuum p x * log x ≤ d + k) :
    vacuum p (r*x) * log (r*x) ≤ d + k/r := by
  have hr' := zero_lt_one.trans hr
  have hl := zero_lt_one.trans_le hx
  have hv : 0 ≤ vacuum p (r*x) := by
    have hh : 0 ≤ 1/(r*x) := by positivity
    exact mul_nonneg (by positivity) (hp.zero.ge.trans
      (hp.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl hh hh hh le_rfl))
  have h₀ := plane_increment hp hx' hr.le
  have h₁ := mul_le_mul_of_nonneg_right h₀ hl.le
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hl).mp ht)
    (show 0 ≤ r^6-1 by exact sub_nonneg.mpr (one_le_pow₀ hr.le))
  have h₃ : r^2 * vacuum p (r*x) * log x ≤ d + k + (r-1) * (c*geom r) := by
    unfold geom
    linarith only [h₁,h₂,hi]
  have h₄ : log (r*x) ≤ log x * (1+(r-1)/log x) := by
    rw [log_mul hr'.ne' hx'.ne', mul_add, mul_one, mul_div_cancel₀ _ hl.ne']
    linarith only [log_le_sub_one_of_pos hr']
  have hr₁ := sub_nonneg.mpr hr.le
  have hr₂ : 1+(r-1)/log x ≤ r := by linarith only [div_le_self hr₁ hx]
  have h₅ : r^2 * (vacuum p (r*x) * log (r*x)) ≤
      (d + k + (r-1) * (c*geom r)) * (1+(r-1)/log x) := by
    have hi' := mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg r) hv)
    linarith only [hi',mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ 1 + (r-1)/log x by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  have hg : 0 ≤ geom r := by unfold geom; positivity
  rw [mul_add (r^2) d, show r^2 * (k/r) = k*r by field_simp]
  simp only [div_eq_mul_inv] at h₅ hs hr₂
  linarith only [h₅, mul_le_mul_of_nonneg_left hs hr₁,
    mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ k + (r-1)*(c*geom r) by positivity),
    mul_nonneg hd.le (sq_nonneg (r-1))]

private lemma grid_vacuum (hh : 0 < h) (hc : 0 < c)
    (test : ∀ᶠ n : ℕ in atTop, plane p (h*n) ≤ c / log (h*n))
    {a : ℝ} (ha : 3*c < a) :
    ∀ᶠ n : ℕ in atTop, vacuum p (h*n) * log (h*n) ≤ a := by
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((test.and (step_limit hh hd)).and (eventually_gt_atTop 0))
  have hN' : (0:ℝ) < N := by exact_mod_cast (hN N le_rfl).2
  let B := |vacuum p (h*N) * log (h*N)| * N
  have hb : 0 ≤ B := by unfold B; positivity
  have hd₀ : 0 < d := by linarith
  have hI (n : ℕ) (hn : N ≤ n) : vacuum p (h*n) * log (h*n) ≤ d + B/n := by
    induction n, hn using Nat.le_induction with
    | base =>
      dsimp [B]
      rw [mul_div_cancel_right₀ _ hN'.ne']
      exact (le_abs_self _).trans (le_add_of_nonneg_left hd₀.le)
    | succ k hk ih =>
      obtain ⟨⟨ht,h₁,h₂⟩,hk₀⟩ := hN k hk
      have hk' : (0:ℝ) < k := by exact_mod_cast hk₀
      have hv := advance hp h₁ (by positivity)
        (show 1 < 1+1/(k:ℝ) by simp [hk']) hc hd₀ (by positivity) ht h₂ ih
      rw [show (1+1/(k:ℝ)) * (h*k) = h*(k+1) by field_simp,
        show B/k/(1+1/(k:ℝ)) = B/(k+1) by field_simp] at hv
      simpa using hv
  have lim : Tendsto (fun n : ℕ => d + B/n) atTop (𝓝 d) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop B).const_add d
  filter_upwards [eventually_ge_atTop N, lim.eventually (gt_mem_nhds hd')] with n hn hm
  exact (hI n hn).trans hm.le

/-- Only one rectangular pressure measurement per integer scale.
The side lengths of the two remaining finite cycles are h*n and h*n/2. -/
theorem plane_tail (hh : 0 < h) (hc : 0 < c)
    (test : ∀ᶠ n : ℕ in atTop, excess p (h*n) ≤ c / log (h*n))
    {a : ℝ} (ha : 19/20*c < a) :
    ∀ᶠ x in atTop, vacuum p x ≤ a / log x := by
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  have hd₀ : 0 < d := by linarith
  have hgrid := grid_vacuum hp hh (by positivity) (grid_plane hp hh hc test)
    (show 3*(19/60*c) < d by linarith)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => (1 + 1/(n:ℝ))^5*d) atTop (𝓝 d) := by
    simpa using (((hn.const_div_atTop 1).const_add 1).pow 5).mul_const d
  have hl := tendsto_log_atTop.comp (hn.const_mul_atTop hh)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hgrid.and (hl.eventually (eventually_ge_atTop 1))).and
      ((hr.eventually (gt_mem_nhds hd')).and (eventually_gt_atTop 0)))
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (h*N)] with x hx h'
  let n := ⌊x/h⌋₊
  have hx' := zero_lt_one.trans hx
  obtain ⟨⟨hn₁,hn₂⟩,hn₃,hn₄⟩ := hN n <| Nat.le_floor ((le_div_iff₀ hh).mpr (by rwa [mul_comm]))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn₄
  have hn₅ : 1 ≤ log (h*n) := hn₂
  let r := 1+1/(n:ℝ)
  have hr' : 0 < r := by unfold r; positivity
  have hm : h*n ≤ x := by
    rw [mul_comm]
    exact (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have hM : x ≤ r * (h*n) := by
    have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
    exact hu.le.trans_eq (by unfold r; field_simp; ring)
  have hv : vacuum p x ≤ r^4 * vacuum p (h*n) := by
    have hj := one_div_le_one_div_of_le (by positivity) hm
    have hz : 0 ≤ 1/(h*n) := by positivity
    have h₀ : 0 ≤ face p (1/(h*n)) := hp.zero.ge.trans
      (hp.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl hz hz hz le_rfl)
    have hw : face p (1/x) ≤ face p (1/(h*n)) := hp.mono _ _ _ _
      _ _ _ _ (by positivity) (by positivity) (by positivity) le_rfl hj hj hj le_rfl
    unfold vacuum
    rw [← mul_assoc, ← mul_pow]
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ x^4)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx'.le hM 4) h₀)
  have hL : log x ≤ r * log (h*n) := by
    apply (log_le_log hx' hM).trans
    rw [log_mul hr'.ne' (by positivity)]
    have hr₁ : 1 ≤ r := by unfold r; simp [hn'.le]
    linarith only [log_le_sub_one_of_pos hr', mul_nonneg (sub_nonneg.mpr hr₁)
      (sub_nonneg.mpr hn₅)]
  rw [le_div_iff₀ (log_pos hx)]
  have he := mul_le_mul_of_nonneg_right hv (log_pos hx).le
  have h₀ : 0 ≤ vacuum p (h*n) := by
    have hz : 0 ≤ 1/(h*n) := by positivity
    exact mul_nonneg (by positivity) (hp.zero.ge.trans
      (hp.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl hz hz hz le_rfl))
  refine _root_.le_trans ?_ (show r^5*d ≤ a from hn₃.le)
  linarith only [he, mul_le_mul_of_nonneg_left hL
    (show 0 ≤ r^4 * vacuum p (h*n) by positivity),
    mul_le_mul_of_nonneg_left hn₁ (show 0 ≤ r^5 by positivity)]

/-- The measured excess controls the gap above a finite vacuum band.
As in the cube test, the spectral law and the ground energy comparison
use the same vacuum subtraction as the pressure. -/
theorem plane_gap {ι : Type*} {Z : Band.Boxes} {E : Band.Energy ι}
    (law : Band.Law Z E) (ground : ∀ y, 0 < y → ∀ i, -y * E y y y i ≤ vacuum p y)
    (hh : 0 < h) (hc : 0 < c) (hc' : c < 5 / 19)
    (test : ∀ᶠ n : ℕ in atTop, excess p (h*n) ≤ c/log (h*n)) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ B : Set ι, B.Finite ∧ B.ncard = N ∧
        (∀ i ∈ B, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ B, log 2 / (2*s) ≤ E t t t i) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 19/20*c < 1/4 by linarith)
  apply law.logarithmic_test (by linarith : 0 < a) ha'
  filter_upwards [plane_tail hp hh hc test ha, eventually_gt_atTop 0] with y hy hy' i
  exact (ground y hy' i).trans hy

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal
