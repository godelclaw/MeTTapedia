import Mettapedia.QuantumTheory.YangMills.ThermalCube
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Extending three periods at fixed temperature

A geometric subdivision makes the three spatial increments simultaneous
in the limit. The three boundary pressures then enter with cubic, linear
and bounded growth respectively. Only one infinite period is needed for
the squared-temperature interpolation.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal

variable {p : Pressure} {u x y : ℝ}

/-- The absolute log trace multiplied by the fourth power of the
temperature u, at spatial to temporal aspect ratio x. -/
def spatial (p : Pressure) (u x : ℝ) :=
  x^3 * p (u/x) (u/x) (u/x) u

variable (h : Regular p)
include h

private theorem expand_face {b d : ℝ} (hu : 0 ≤ u) (hx : 1 ≤ x)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    p (u/x) b d 0 ≤ p b d 0 0 + (1/x)^2 * (p u b d 0 - p b d 0 0) := by
  have hx' := zero_lt_one.trans_le hx
  have ht := (h.square b d hb hd).2 (mem_Ici.mpr (sq_nonneg u)) (mem_Ici.mpr le_rfl)
    (sq_nonneg (1/x)) (show 0 ≤ 1 - (1/x)^2 from sub_nonneg.mpr (pow_le_one₀ (by positivity)
      ((div_le_one hx').mpr hx))) (by ring)
  rw [show (1/x)^2 • u^2 + (1-(1/x)^2) • (0:ℝ) = (u/x)^2 by
    simp only [smul_eq_mul, mul_zero, add_zero]; ring] at ht
  simp only [sqrt_sq hu, sqrt_sq (show 0 ≤ u/x by positivity),
    sqrt_zero, smul_eq_mul, h.cycle 0 b d] at ht
  linarith only [ht]

theorem spatial_face (hu : 0 ≤ u) (hx : 1 ≤ x) :
    p (u/x) (u/x) u 0 ≤ p u 0 0 0 + (1/x)^2 * (2*(p u u 0 0 - p u 0 0 0))
      + (1/x)^4 * (face p u - 2*p u u 0 0 + p u 0 0 0) := by
  have hx' := zero_lt_one.trans_le hx
  have h₀ := expand_face h hu hx (show 0 ≤ u/x by positivity) hu
  have h₁ := expand_face h hu hx hu le_rfl
  have h₂ := expand_face h hu hx hu hu
  rw [h.cycle u (u/x) u] at h₀
  unfold face
  have hm : 0 ≤ 1 - (1/x)^2 :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) ((div_le_one hx').mpr hx))
  linarith only [h₀, mul_le_mul_of_nonneg_left h₁ hm,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (1/x))]

private theorem extend_spatial {s t b c d B : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hst : s ≤ t) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hm : p b c d 0 ≤ B) :
    p s b c d - B ≤ s/t * (p b c d t - B) := by
  have hi := interpolate h hs hst ht hb hc hd
  rw [h.rotate 0, h.rotate t] at hi
  linarith only [hi, mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ((div_le_one ht).mpr hst))]

theorem spatial_step (hu : 0 < u) (hx : 1 ≤ x) (hxy : x ≤ y) :
    spatial p u y - spatial p u x ≤ (y^3-x^3)*p (u/x) (u/x) u 0 := by
  have hx' := zero_lt_one.trans_le hx
  have hy := hx'.trans_le hxy
  let s := u/y
  let t := u/x
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hst : s ≤ t := div_le_div_of_nonneg_left hu.le hx' hxy
  have h₁ := extend_spatial h ht hs hst hs hs hu.le
    (h.mono s s u 0 t t u 0 hs hs hu.le le_rfl hst hst le_rfl le_rfl)
  have h₂ := extend_spatial h ht hs hst hs hu.le ht.le
    ((h.mono s u t 0 t u t 0 hs hu.le ht.le le_rfl hst le_rfl le_rfl le_rfl).trans_eq
      (h.cycle t t u).symm)
  have h₃ := extend_spatial h ht hs hst hu.le ht.le ht.le (h.cycle u t t).le
  have hr := div_nonneg hs ht.le
  have hh := h₁.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left h₃ hr)) hr)
  rw [h.rotate u t t t, show s/t = x/y by unfold s t; field_simp] at hh
  have hv := mul_le_mul_of_nonneg_left hh (show 0 ≤ y^3 by positivity)
  have he : ∀ a : ℝ, y^3 * (x/y * (x/y * (x/y * a))) = x^3 * a :=
    fun a => by field_simp
  rw [he] at hv
  unfold spatial
  unfold s t at hv
  linarith only [hv]

omit h in
private theorem mesh {F : ℝ → ℝ} {a b d r : ℝ}
    (hf : ∀ x y, 1 ≤ x → x ≤ y →
      F y - F x ≤ (y^3-x^3)*(a + (1/x)^2 * b + (1/x)^4 * d))
    (hr : 1 ≤ r) (n : ℕ) :
    F (r^n) - F 1 ≤ ((r^n)^3-1)*a +
      (r^2+r+1)*(r^n-1)*b + r*(r^2+r+1)*(1-1/r^n)*d := by
  have hr' := zero_lt_one.trans_le hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hn := one_le_pow₀ (n := n) hr
    have hh := hf (r^n) (r^n*r) hn (le_mul_of_one_le_right (zero_le_one.trans hn) hr)
    generalize r^n = x at *
    have hx := zero_lt_one.trans_le hn
    rw [show ((x*r)^3-x^3)*(a + (1/x)^2*b + (1/x)^4*d) =
      ((x*r)^3-x^3)*a + (r^2+r+1)*(x*r-x)*b + r*(r^2+r+1)*(1/x-1/(x*r))*d by
        field_simp
        ring] at hh
    linarith only [ih,hh]

omit h in
/-- Integrating a three-power upper estimate by subdivisions in a
geometric progression. No continuity of F is required. -/
theorem refine_spatial {F : ℝ → ℝ} {a b d : ℝ}
    (hf : ∀ x y, 1 ≤ x → x ≤ y →
      F y - F x ≤ (y^3-x^3)*(a + (1/x)^2 * b + (1/x)^4 * d))
    (hx : 1 ≤ x) :
    F x - F 1 ≤ (x^3-1)*a + 3*(x-1)*b + 3*(1-1/x)*d := by
  let r (n : ℕ) := exp (log x / n)
  have hl : Tendsto r atTop (𝓝 1) := by
    simpa [r,Function.comp_def] using (continuous_exp.tendsto 0).comp
      (tendsto_natCast_atTop_atTop.const_div_atTop (log x))
  let J (v : ℝ) := (x^3-1)*a + (v^2+v+1)*(x-1)*b + v*(v^2+v+1)*(1-1/x)*d
  have hc : Continuous J := by unfold J; fun_prop
  rw [show (x^3-1)*a + 3*(x-1)*b + 3*(1-1/x)*d = J 1 by unfold J; ring]
  apply ge_of_tendsto ((hc.tendsto 1).comp hl)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (r n)^n = x := by
    unfold r
    rw [← exp_nat_mul, mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),
      exp_log (zero_lt_one.trans_le hx)]
  have hr : 1 ≤ r n := one_le_exp_iff.mpr (div_nonneg (log_nonneg hx) (by positivity))
  have hm := mesh hf hr n
  rw [he] at hm
  exact hm

/-- All three spatial lengths grow by the same factor. The term
involving the pressure with two finite periods is linear in x. -/
theorem spatial_growth (hu : 0 < u) (hx : 1 ≤ x) :
    spatial p u x - cube p u ≤
      (x^3-1) * p u 0 0 0 + 6*(x-1)*(p u u 0 0 - p u 0 0 0)
         + 3*(1-1/x)*(face p u - 2*p u u 0 0 + p u 0 0 0) := by
  have hi := refine_spatial (F := spatial p u)
    (fun z w hz hzw => (spatial_step h hu hz hzw).trans
      (mul_le_mul_of_nonneg_left (spatial_face h hu.le hz)
        (sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans hz) hzw 3)))) hx
  rw [show spatial p u 1 = cube p u by simp [spatial,cube]] at hi
  linarith only [hi]

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal
