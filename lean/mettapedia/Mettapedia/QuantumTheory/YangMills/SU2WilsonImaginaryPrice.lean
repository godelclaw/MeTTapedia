import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mettapedia.QuantumTheory.YangMills.SU2WilsonComplexNormalizer
import Mettapedia.QuantumTheory.YangMills.SU2WilsonRadialSupport

/-!
# Cost of a matched imaginary rotation in an averaged Wilson row

Use the excess of the hyperbolic cosine over one to measure each
imaginary displacement. A capped displacement of the crossing link
pays for the inverse normalizer even at large output frequencies.
The estimate is on the displaced integrand.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonImaginaryPrice

open SU2WilsonAveragedHessian SU2WilsonRadialSupport SU2WilsonComplexNormalizer
open SU2WilsonAveragedNormalizer (radialMean_scale)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open SU2WilsonCouplingOrder (coefficient_le_three_halves)

variable {s p a X Y r z : ℝ}

/-- The excess of the hyperbolic cosine for the relative rotation
when the two axes agree and the angles are nonnegative. -/
def relative (X Y : ℝ) :=
  X + (1+X)*Y - Real.sqrt (X*(2+X)*Y*(2+Y))

theorem relative_cosh {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    relative (Real.cosh x-1) (Real.cosh y-1) = Real.cosh (x-y)-1 := by
  have he (u : ℝ) : (Real.cosh u-1)*(2+(Real.cosh u-1)) = Real.sinh u ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  unfold relative
  rw [mul_assoc ((Real.cosh x-1)*(2+(Real.cosh x-1))), he, he,
    ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.sinh_nonneg_iff.mpr hx)
      (Real.sinh_nonneg_iff.mpr hy)), Real.cosh_sub]
  ring

theorem limits (hx : 0 ≤ X) (ha : 0 ≤ a) (hu : a ≤ 1/8)
    (hy : Y = a^2 * min X 8) :
    0 ≤ Y ∧ Y ≤ 1/8 ∧ 64*Y ≤ X ∧ Y ≤ a^2 * X := by
  have he : a^2 ≤ 1/64 := by nlinarith
  rw [hy]
  have h := mul_le_mul_of_nonneg_left (min_le_left X 8) (sq_nonneg a)
  refine ⟨by positivity, ?_, ?_, h⟩
  · linarith [mul_le_mul_of_nonneg_left (min_le_right X 8) (sq_nonneg a)]
  · nlinarith

theorem relative_bounds (hy : 0 ≤ Y) (hz : Y ≤ 1/8) (hl : 64*Y ≤ X) :
    2*Y ≤ relative X Y ∧ relative X Y ≤ X := by
  have hx : 0 ≤ X := by linarith
  let A := Real.sqrt (X*(2+X)*Y*(2+Y))
  have hs : A^2 = X*(2+X)*Y*(2+Y) := Real.sq_sqrt (by positivity)
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  change 2*Y ≤ X+(1+X)*Y-A ∧ X+(1+X)*Y-A ≤ X
  constructor
  · have h : (X+2)*Y ≤ 5*X/32 := by nlinarith
    have h' := mul_le_mul h (show 2+Y ≤ 17/8 by linarith) (by positivity) (by positivity)
    have h'' : A^2 ≤ (3*X/4)^2 := by
      linarith only [hs,mul_le_mul_of_nonneg_left h' hx,sq_nonneg X]
    nlinarith [(sq_le_sq₀ ha (by positivity)).mp h'']
  · have h : ((1+X)*Y)^2 ≤ A^2 := by
      linarith only [hs,mul_nonneg hy (show 0 ≤ 2*X*(2+X)-Y by nlinarith)]
    linarith [(sq_le_sq₀ (by positivity) ha).mp h]

private theorem root_gain (hx : 0 ≤ X) (ha : 0 ≤ a) (hu : a ≤ 1/8)
    (hp : 0 ≤ p) (hv : p ≤ 1/8) (hy : Y = a^2 * min X 8) :
    (X+p+p*Y)*Y + (2*a-p*a^2)*X ≤ Real.sqrt (X*(2+X)*Y*(2+Y)) := by
  obtain ⟨hy0,hy1,_,_⟩ := limits hx ha hu hy
  have he := Real.sq_sqrt (show 0 ≤ X*(2+X)*Y*(2+Y) by positivity)
  have hn := Real.sqrt_nonneg (X*(2+X)*Y*(2+Y))
  rcases le_total X 8 with h|h
  · rw [min_eq_left h] at hy
    have hr : (a*X*(2+X/4))^2 ≤ X*(2+X)*Y*(2+Y) := by
      have h' : (2+X/4)^2 ≤ (2+X)*(2+Y) := by nlinarith
      rw [mul_pow]
      convert! mul_le_mul_of_nonneg_left h' (sq_nonneg (a*X)) using 1
      rw [hy]
      ring
    have ht : a+p*a^3 ≤ 1/4 := by
      have he3 := pow_le_pow_left₀ ha hu 3
      nlinarith [mul_le_mul hv he3 (by positivity) (by norm_num)]
    apply le_trans _ ((sq_le_sq₀ (by positivity) hn).mp (hr.trans_eq he.symm))
    rw [hy]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ a*X^2 by positivity)]
  · rw [min_eq_right h] at hy
    have hr : (4*a*X)^2 ≤ X*(2+X)*Y*(2+Y) := by
      have h' : 2*X ≤ (2+X)*(2+Y) := by nlinarith
      rw [hy]
      rw [hy] at h'
      linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ a^2*X by positivity)]
    apply le_trans _ ((sq_le_sq₀ (by positivity) hn).mp (hr.trans_eq he.symm))
    have ht : X+p+p*Y ≤ 2*X := by nlinarith
    have hz : Y ≤ a := by rw [hy]; nlinarith
    linarith only [mul_le_mul ht hz hy0 (by positivity), mul_nonneg
      (show 0 ≤ p*a^2 by positivity) hx]

theorem angular (hx : 0 ≤ X) (ha : 0 ≤ a) (hu : a ≤ 1/8)
    (hp : 0 ≤ p) (hv : p ≤ 1/8) (hy : Y = a^2 * min X 8) :
    (1-p)*X + p*relative X Y - p*(1-p)*Y + p^2*Y^2 ≤ (1-p*a)^2 * X := by
  unfold relative
  linarith only [mul_le_mul_of_nonneg_left (root_gain hx ha hu hp hv hy) hp]

private theorem slope (hs : 0 ≤ s) (hp : 0 ≤ p) (hy : 0 ≤ Y) {t : ℝ} (ht : 1/2 ≤ t)
    (ht' : t ≤ 1+p*Y) :
    0 ≤ s*radialMean s t/t ∧ s*radialMean s t/t ≤ 2*s ∧
    s-2-s*p*Y ≤ s*radialMean s t/t := by
  let R := 1+p*Y
  have ht0 : 0 < t := by linarith
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 < R := by linarith
  refine ⟨div_nonneg (mul_nonneg hs (radialMean_nonneg hs ht0.le)) ht0.le,
    (div_le_iff₀ ht0).mpr ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (radialMean_le_one s t) hs]
  have hc : s*R*(1-radialMean (s*R) 1) ≤ 3/2 :=
    coefficient_le_three_halves (mul_nonneg hs hr0.le)
  rw [← radialMean_scale] at hc
  have hx := ratio hs (mem_Ioi.mpr ht0) (mem_Ioi.mpr hr0) ht'
  apply le_trans _ (show s * (radialMean s R/R) ≤ s * radialMean s t/t by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx hs)
  rw [← mul_div_assoc, le_div_iff₀ hr0]
  have he : s*(1-radialMean s R) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hR
      (mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s R)))
    linarith
  calc
    _ = s-2-2*p*Y-s*(p*Y)^2 := by unfold R; ring
    _ ≤ _ := by linarith only [he, mul_nonneg hs (sq_nonneg (p*Y)), mul_nonneg hp hy]

theorem normalizer_price (hs : 0 ≤ s) (hp : 0 ≤ p) (hv : p ≤ 1/8)
    (hy : 0 ≤ Y) (hy' : Y ≤ 1/8) (hr : 5/8 ≤ r) (hr' : r ≤ 1)
    (hz : p*(1-p)-(1-r^2)/2 ≤ z) (hz' : z ≤ p)
    (q : ℍ[ℂ]) (hq : (squaredRadius q).re = r^2+2*z*Y) :
    Real.log (radialZ s r) - Real.log ‖normalizer q s‖ ≤
      (s*(1-r^2)-s*p*(1-p)+2*p+s*p^2*Y)*Y := by
  have hr0 : 0 < r := by linarith
  have hd : 0 ≤ 1-r^2 := by nlinarith
  have hl : -1/2 ≤ z := by nlinarith
  have hr2 : 1/4 ≤ (squaredRadius q).re := by
    rw [hq]
    nlinarith
  let t := Real.sqrt (squaredRadius q).re
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = (squaredRadius q).re := Real.sq_sqrt (by linarith)
  have ht1 : 1/2 ≤ t := by nlinarith
  have ht2 : t ≤ 1+p*Y := by
    apply (sq_le_sq₀ ht0 (by positivity)).mp
    nlinarith [sq_nonneg (p*Y)]
  have ht3 : 0 < t := by linarith
  have hq1 : radialZ s t ≤ ‖normalizer q s‖ := lower q hs ht
  have hu := Real.log_le_log (radialZ_pos s t) hq1
  have hrz := radial hs ht3 hr0.le
  rw [ht, hq] at hrz
  have he : s * radialMean s t / (2*t) * (r^2 - (r^2 + 2*z*Y)) =
      -(s*radialMean s t/t)*z*Y := by field_simp; ring
  rw [he] at hrz
  obtain ⟨hc,hu',hv'⟩ := slope hs hp hy ht1 ht2
  have h1 := mul_le_mul_of_nonneg_left hz hc
  have h2 := mul_le_mul_of_nonneg_right hu' hd
  have h3 := mul_le_mul_of_nonneg_right hv' (show 0 ≤ p*(1-p) by nlinarith)
  have h4 : -(s*radialMean s t/t)*z ≤ s*(1-r^2)-s*p*(1-p)+2*p+s*p^2*Y := by
    linarith only [h1,h2,h3,sq_nonneg p,mul_nonneg (mul_nonneg hs (pow_nonneg hp 3)) hy]
  linarith only [hu, hrz, mul_le_mul_of_nonneg_right h4 hy]

/-- Single-row log modulus estimate. The two real pairings A and B
include their weights in the average. The incoming squared radius is
r² and its continued real part is r² + 2zY. -/
theorem row (hs : 0 ≤ s) (hp : 0 ≤ p) (hv : p ≤ 1/8)
    (hx : 0 ≤ X) (ha : 0 ≤ a) (hua : a ≤ p) (hy : Y = a^2 * min X 8)
    (hr : 5/8 ≤ r) (hr' : r ≤ 1)
    (hz : p*(1-p)-(1-r^2)/2 ≤ z) (hz' : z ≤ p)
    (q : ℍ[ℂ]) (hq : (squaredRadius q).re = r^2+2*z*Y)
    {A B : ℝ} (hA : A ≤ 1-p) (hB : A+B ≤ r) :
    s*(X*A + relative X Y*B) + Real.log (radialZ s r) - Real.log ‖normalizer q s‖ ≤
      (s*(1-p*a)^2 + 2*p*a^2)*X := by
  obtain ⟨hl,hu,ht,he⟩ := limits hx ha (hua.trans hv) hy
  obtain ⟨hlr,hur⟩ := relative_bounds hl hu ht
  have hd : 0 ≤ 1-r^2 := by nlinarith
  have h : X*A + relative X Y*B + Y*(1-r^2) ≤ (1-p)*X + p*relative X Y := by
    have hh : A+B ≤ 1-(1-r^2)/2 := by nlinarith [sq_nonneg (1-r)]
    linarith only [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hur),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ relative X Y by linarith),
      mul_le_mul_of_nonneg_right hlr hd]
  have hc := normalizer_price hs hp hv hl hu hr hr' hz hz' q hq
  have h1 := angular hx ha (hua.trans hv) hp hv hy
  linarith only [hc, mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_left h1 hs,
    mul_le_mul_of_nonneg_left he hp]

/-- If the exterior contribution has length at most 1 - 2p, the
undisplaced center costs less than the same upper bound. -/
theorem unmoved (hs : 0 ≤ s) (hp : 0 ≤ p) (hv : p ≤ 1/8)
    (hx : 0 ≤ X) (hua : a ≤ p) {A : ℝ} (hA : A ≤ 1-p) :
    s*X*A ≤ (s*(1-p*a)^2 + 2*p*a^2)*X := by
  have h : A ≤ (1-p*a)^2 := by nlinarith [sq_nonneg (p*a)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ s*X by positivity),
    show 0 ≤ p*a^2*X by positivity]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonImaginaryPrice
