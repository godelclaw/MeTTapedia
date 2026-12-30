import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination

/-!
# Degree needed for exponential localization on a circle

A polynomial bounded by a constant times exp(-T |z-1|) on the unit circle,
with a nonvanishing peak at one, must have degree at least of order T log T.
We test the boundary envelope by a holomorphic sum at dyadic frequencies.
Its real part has uniformly bounded growth away from one on the circle
but acquires a factor for each frequency at a nearby interior point.
-/

set_option autoImplicit false

noncomputable section

open Metric

namespace Mettapedia.Analysis.PolynomialLocalizationDegree

private def barrier : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n+1, z => 1 - z + barrier n (z^2) / 2

private lemma barrier_diff (n : ℕ) : Differentiable ℂ (barrier n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    change Differentiable ℂ fun z => 1 - z + barrier n (z^2) / 2
    exact ((differentiable_const _).sub differentiable_id).add
      ((ih.comp (differentiable_id.pow 2)).div_const _)

private lemma chord_step {z : ℂ} (hz : ‖z‖ = 1) :
    1 - z.re + (8 * ‖z^2 - 1‖ - ‖z^2 - 1‖^2) / 2 ≤
        8 * ‖z - 1‖ - ‖z - 1‖^2 := by
  have h : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hz]
    simp
    ring
  have h' : ‖z + 1‖ ^ 2 = 4 - ‖z - 1‖^2 := by
    rw [h, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq, hz]
    simp
    ring
  have hsq : ‖z^2 - 1‖ ^ 2 = ‖z - 1‖^2 * (4 - ‖z - 1‖^2) := by
    rw [show z^2 - 1 = (z - 1) * (z + 1) by ring, norm_mul, mul_pow, h']
  have hb : ‖z - 1‖ ≤ 2 := by
    simpa [hz, one_add_one_eq_two] using norm_sub_le z 1
  have ha : ‖z^2 - 1‖ ≤ 2 := by
    exact (norm_sub_le (z^2) 1).trans (by rw [norm_pow, hz, norm_one]; norm_num)
  have hle : ‖z^2 - 1‖ ≤ 2 * ‖z - 1‖ := by
    nlinarith [sq_nonneg (‖z - 1‖^2), norm_nonneg (z - 1)]
  have hp := mul_le_mul_of_nonneg_left (show 2 * ‖z - 1‖ + ‖z^2 - 1‖ ≤ 8 by linarith)
    (sub_nonneg.mpr hle)
  nlinarith [sq_nonneg ‖z - 1‖]

private lemma barrier_circle (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    (barrier n z).re ≤ 8 * ‖z - 1‖ - ‖z - 1‖^2 := by
  induction n generalizing z with
  | zero =>
    have h : ‖z - 1‖ ≤ 2 := by
      simpa [hz, one_add_one_eq_two] using norm_sub_le z 1
    change (0 : ℝ) ≤ _
    nlinarith [norm_nonneg (z - 1)]
  | succ n ih =>
    rw [barrier]
    have h := ih (z^2) (by simp [norm_pow, hz])
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    linarith [chord_step hz]

private lemma radial (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    n * (1 - r) * r^(2^n) ≤ r * (barrier n (r : ℂ)).re := by
  induction n generalizing r with
  | zero => simp [barrier]
  | succ n ih =>
    have h := ih (sq_nonneg r) (by nlinarith : r^2 ≤ 1)
    rw [Complex.ofReal_pow, ← pow_mul, mul_comm 2 (2^n), ← pow_succ] at h
    have hpow : r^(2^(n+1)) ≤ r :=
      pow_le_of_le_one hr hr' (by positivity)
    rcases hr.eq_or_lt with he | hp
    · simp [← he, zero_pow (show 2^(n+1) ≠ (0 : ℕ) by positivity)]
    have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (sq_nonneg (1-r))) (pow_nonneg hr (2^(n+1)))
    rw [barrier, Nat.cast_succ]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.ofReal_re]
    apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ)*r by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (mul_nonneg hr (sub_nonneg.mpr hr'))]

private lemma disk_bound {C : ℝ} {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ C) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hd.diffContOnCl
  · intro y hy
    apply h
    simpa [frontier_ball _ (one_ne_zero : (1 : ℝ) ≠ 0)] using hy
  · simpa [closure_ball _ (one_ne_zero : (1 : ℝ) ≠ 0)] using hz

open Polynomial

private lemma reciprocal (p : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    (reflect p.natDegree p).eval z⁻¹ * z^p.natDegree = p.eval z := by
  let _ := invertibleOfNonzero hz
  simpa [invOf_eq_inv] using eval₂_reflect_mul_pow (RingHom.id _) z p.natDegree p le_rfl

private lemma growth {p : ℂ[X]} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, ‖z‖ = 1 → ‖p.eval z‖ ≤ C) (a : ℝ) (ha : 0 ≤ a)
    (z : ℂ) (hz : ‖z‖ ≤ 1 + a) :
    ‖p.eval z‖ ≤ C * Real.exp (p.natDegree * a) := by
  rcases le_or_gt ‖z‖ 1 with hi | ho
  · exact (disk_bound p.differentiable h z hi).trans (le_mul_of_one_le_right hC
      (Real.one_le_exp (by positivity)))
  have hr : ∀ w : ℂ, ‖w‖ = 1 → ‖(reflect p.natDegree p).eval w‖ ≤ C := by
    intro w hw
    have hwi : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
    have hw0 : w⁻¹ ≠ 0 := norm_pos_iff.mp (by rw [hwi]; norm_num)
    have he := h w⁻¹ hwi
    rwa [← reciprocal p hw0, norm_mul, norm_pow, hwi, one_pow, mul_one, inv_inv] at he
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [← reciprocal p hz0, norm_mul, norm_pow, Real.exp_nat_mul]
  exact mul_le_mul
    (disk_bound (reflect p.natDegree p).differentiable hr z⁻¹
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ ho.le))
    (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (by linarith [Real.add_one_le_exp a])) _)
    (by positivity) hC

private lemma weighted {p : ℂ[X]} {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ C * Real.exp (-T * ‖z - 1‖))
    (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ * Real.exp (T / 8 * (barrier n z).re) ≤ C := by
  let f (z : ℂ) := p.eval z * Complex.exp ((↑(T / 8 : ℝ) : ℂ) * barrier n z)
  have hd : Differentiable ℂ f := p.differentiable.mul
    (((barrier_diff n).const_mul _).cexp)
  have hn (w : ℂ) : ‖f w‖ = ‖p.eval w‖ * Real.exp (T / 8 * (barrier n w).re) := by
    simp [f, Complex.norm_exp]
  rw [← hn]
  refine disk_bound hd ?_ z hz
  intro w hw
  rw [hn]
  refine (mul_le_mul_of_nonneg_right (h w hw) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_of_le_one_right hC
  apply Real.exp_le_one_iff.mpr
  have hb : (barrier n w).re ≤ 8 * ‖w - 1‖ :=
    (barrier_circle n w hw).trans (sub_le_self _ (sq_nonneg _))
  linarith [mul_le_mul_of_nonneg_left hb hT]

private lemma radial_half (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hs : 2^n * x ≤ (1 : ℝ) / 2) :
    n * x / 2 ≤ (barrier n (↑(1 - x : ℝ) : ℂ)).re := by
  have he : x ≤ 1 / 2 := (le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hs
  have hr : 0 < 1 - x := by linarith
  have hb : (1:ℝ) / 2 ≤ (1-x)^(2^n) := by
    have hh := one_add_mul_le_pow (by linarith : -2 ≤ -x) (2^n)
    push_cast at hh
    rw [sub_eq_add_neg]
    linarith
  have ha := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (n:ℝ) * x)
  have hc := radial n hr.le (by linarith)
  have hh : (n : ℝ) * x / 2 ≤
      (1-x) * (barrier n (↑(1 - x : ℝ) : ℂ)).re := by linarith
  apply le_of_mul_le_mul_left _ hr
  exact (mul_le_of_le_one_left (by positivity) (show 1-x ≤ 1 by linarith)).trans hh

private lemma peak {p : ℂ[X]} {C T : ℝ} (hC : 1 ≤ C) (hT : 1 ≤ T)
    (h1 : 1 ≤ ‖p.eval 1‖) (h : ∀ z, ‖z‖ = 1 → ‖p.eval z‖ ≤ C)
    (x : ℝ) (hx : 0 < x)
    (he : 4 * C * Real.exp 1 * (p.natDegree + T) * x = 1) :
    1 / 2 ≤ ‖p.eval (↑(1-x : ℝ) : ℂ)‖ := by
  let a := (p.natDegree + T)⁻¹
  have hn : 0 < (p.natDegree:ℝ) + T := by positivity
  have ha : 0 < a := inv_pos.mpr hn
  have hc : 1 ≤ C * Real.exp 1 := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_exp zero_le_one)
  have hm : Set.MapsTo (fun z => p.eval z) (ball (1:ℂ) a)
      (closedBall (p.eval 1) (2 * C * Real.exp 1)) := by
    intro z hz
    rw [mem_ball, dist_eq_norm_sub] at hz
    have hz' : ‖z‖ ≤ 1 + a := by
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith
    have hna : (p.natDegree:ℝ) * a ≤ 1 := by
      rw [show a = (p.natDegree + T)⁻¹ from rfl, ← div_eq_mul_inv]
      exact (div_le_one hn).mpr (by linarith)
    have hbound := (growth (by linarith : 0 ≤ C) h _ ha.le z hz').trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hna) (by linarith : 0 ≤ C))
    have hcenter := (h 1 norm_one).trans
      (le_mul_of_one_le_right (by linarith : 0 ≤ C) (Real.one_le_exp zero_le_one))
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hd : dist (↑(1-x : ℝ) : ℂ) 1 = x := by
    rw [dist_eq_norm_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_right_comm,
      sub_self, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hi : (↑(1-x : ℝ) : ℂ) ∈ ball (1:ℂ) a := by
    rw [mem_ball, hd, show a = (p.natDegree + T)⁻¹ from rfl,
      ← one_div, lt_div_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_right hc (mul_pos hn hx).le]
  have hv := Complex.dist_le_div_mul_dist_of_mapsTo_ball p.differentiable.differentiableOn hm hi
  rw [hd, show a = (p.natDegree + T)⁻¹ from rfl, div_inv_eq_mul, dist_comm,
    dist_eq_norm_sub] at hv
  linarith [norm_sub_norm_le (p.eval 1) (p.eval (↑(1-x : ℝ) : ℂ))]

/-- For each dyadic scale through T the exponential boundary envelope costs
a constant times T in the degree budget. The peak is normalized at one.
A Laurent polynomial of order m gives an ordinary polynomial of degree at
most 2m by multiplication by the m-th power on the unit circle. -/
theorem degree_bound {p : ℂ[X]} {C T : ℝ} (hC : 1 ≤ C) (hT : 1 ≤ T)
    (h1 : 1 ≤ ‖p.eval 1‖)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ C * Real.exp (-T * ‖z - 1‖))
    (k : ℕ) (hk : (2 : ℝ)^k ≤ T) :
    T * k ≤ 64 * C * Real.exp 1 * Real.log (2*C) * (p.natDegree + T) := by
  let x := (4 * C * Real.exp 1 * (p.natDegree + T))⁻¹
  have hx : 0 < x := by unfold x; positivity
  have he : 4 * C * Real.exp 1 * (p.natDegree + T) * x = 1 :=
    mul_inv_cancel₀ (by positivity)
  have hc : 1 ≤ C * Real.exp 1 := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_exp zero_le_one)
  have hh : T * x ≤ 1 / 2 := by
    have hi := mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ ((p.natDegree : ℝ) + T) * x)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.natDegree) hx.le]
  have hu : x ≤ 1 / 2 := (le_mul_of_one_le_left hx.le hT).trans hh
  have hl := radial_half k hx ((mul_le_mul_of_nonneg_right hk hx.le).trans hh)
  have h0 : ∀ z, ‖z‖ = 1 → ‖p.eval z‖ ≤ C := by
    intro z hz
    refine (h z hz).trans (mul_le_of_le_one_right (by linarith) ?_)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))
  have hp := peak hC hT h1 h0 x hx he
  have hz : ‖(↑(1-x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hw := weighted (by linarith : 0 ≤ C) (by linarith : 0 ≤ T) h k _ hz
  have hs : T / 8 * (k * x / 2) ≤ Real.log (2*C) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have ht := (mul_le_mul hp (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ T / 8))) (Real.exp_pos _).le (norm_nonneg _)).trans hw
    linarith
  calc
    T * k = T / 8 * (k * x / 2) * (64 * C * Real.exp 1 * (p.natDegree + T)) := by
      linear_combination -(T*k) * he
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right hs
        (by positivity : 0 ≤ 64 * C * Real.exp 1 * (p.natDegree + T))
      linarith

end Mettapedia.Analysis.PolynomialLocalizationDegree
