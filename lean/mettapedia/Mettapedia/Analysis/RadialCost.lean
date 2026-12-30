import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Signed comparisons for radial costs

A cost convex in length and concave in squared length has two useful
supporting inequalities. The first charges the error of a test at a
reference sample. The second bounds the sum at opposite perturbations.
The combination controls the difference of two tests at a common sample
without requiring a uniform positive lower bound on the Hessian.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

namespace Mettapedia.Analysis

/-- On nonnegative radii the supporting slope in length is twice the
radius times the supporting slope in squared length. The latter is
required only away from zero. -/
structure RadialCost where
  val : ℝ → ℝ
  weight : ℝ → ℝ
  zero : val 0 = 0
  positive : ∀ {x}, 0 ≤ x → 0 ≤ weight x
  lower : ∀ {x y}, 0 ≤ x → 0 ≤ y →
    val x + 2 * weight x * x * (y - x) ≤ val y
  upper : ∀ {x y}, 0 < x → 0 ≤ y →
    val y ≤ val x + weight x * (y^2 - x^2)

namespace RadialCost

variable (f : RadialCost) {x y c : ℝ}

theorem nonneg (hx : 0 ≤ x) : 0 ≤ f.val x := by
  simpa only [f.zero,mul_zero,zero_mul,add_zero] using f.lower le_rfl hx

theorem mono (hx : 0 ≤ x) (h : x ≤ y) : f.val x ≤ f.val y :=
  (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (f.positive hx)) hx) (sub_nonneg.mpr h))).trans
      (f.lower hx (hx.trans h))

theorem weight_cost (hx : 0 ≤ x) : f.weight x * x^2 ≤ f.val x := by
  rcases hx.eq_or_lt with he|h
  · subst x
    simp [f.zero]
  have hi := f.upper h (le_refl 0)
  rw [f.zero] at hi
  linarith

theorem weight_le (hx : 0 < x) (h : x ≤ y) : f.weight y ≤ f.weight x := by
  rcases h.eq_or_lt with he|hh
  · rw [he]
  have hy := hx.trans hh
  have hd : 0 < y^2 - x^2 := by nlinarith
  apply le_of_mul_le_mul_right _ hd
  linarith only [f.upper hx hy.le, f.upper hy hx.le]

theorem slope_le (hx : 0 ≤ x) (h : x ≤ y) : f.weight x * x ≤ f.weight y * y := by
  rcases h.eq_or_lt with he|hh
  · rw [he]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hh)
  linarith only [f.lower hx (hx.trans h), f.lower (hx.trans h) hx]

theorem scale (hx : 0 ≤ x) (hc : 1 ≤ c) : f.val (c*x) ≤ c^2 * f.val x := by
  rcases hx.eq_or_lt with he|h
  · subst x
    simp [f.zero]
  have hc' : 0 ≤ c := le_trans zero_le_one hc
  refine (f.upper h (mul_nonneg hc' hx)).trans ?_
  have hi := mul_le_mul_of_nonneg_left (f.weight_cost hx)
    (show 0 ≤ c^2-1 by nlinarith)
  linarith only [hi]

theorem sublinear (hx : 0 ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    f.val (c*x) ≤ c * f.val x := by
  have hw := mul_le_mul_of_nonneg_left (f.lower (mul_nonneg hc hx) hx) hc
  have hz := mul_le_mul_of_nonneg_left (f.lower (mul_nonneg hc hx) (le_refl 0))
    (sub_nonneg.mpr hc')
  rw [f.zero] at hz
  linarith only [hw,hz]

private theorem smaller (hx : 0 ≤ x) (h : x ≤ y) : f.weight y * x^2 ≤ f.val x := by
  rcases hx.eq_or_lt with he|hh
  · subst x
    simp [f.zero]
  exact (mul_le_mul_of_nonneg_right (f.weight_le hh h) (sq_nonneg _)).trans (f.weight_cost hx)

theorem product (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f.weight x * x * y^2 ≤ x*f.val x + y*f.val y := by
  rcases le_total x y with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hx (f.nonneg hx)))
    linarith only [mul_le_mul_of_nonneg_right (f.slope_le hx h) (sq_nonneg y),
      mul_le_mul_of_nonneg_left (f.weight_cost hy) hy]
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hy (f.nonneg hy)))
    linarith only [mul_le_mul_of_nonneg_left ((f.smaller hy h).trans (f.mono hy h)) hx]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def test (z : E) := f.weight ‖z‖ • z

def loss (w z : E) := f.val ‖w‖ - f.val ‖z‖ - 2*⟪f.test z,w-z⟫

@[simp] theorem test_zero : f.test (0 : E) = 0 := by simp [test]

@[simp] theorem test_neg (z : E) : f.test (-z) = -f.test z := by simp [test]

theorem norm_test (z : E) : ‖f.test z‖ = f.weight ‖z‖ * ‖z‖ := by
  rw [test,norm_smul,Real.norm_eq_abs,abs_of_nonneg (f.positive (norm_nonneg _))]

theorem loss_nonneg (w z : E) : 0 ≤ f.loss w z := by
  rw [loss,test,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
  linarith only [f.lower (norm_nonneg z) (norm_nonneg w),
    mul_le_mul_of_nonneg_left (real_inner_le_norm z w) (f.positive (norm_nonneg z))]

theorem perturb (w z a : E) :
    2*⟪f.test z,a⟫ ≤ f.loss w z + f.val ‖w+a‖ - f.val ‖w‖ := by
  have hi := f.loss_nonneg (w+a) z
  simp only [loss,inner_sub_right,inner_add_right] at hi ⊢
  linarith only [hi]

private theorem small_shift (w a : E) (hw : ‖a‖ ≤ ‖w‖) :
    f.val ‖w+a‖ + f.val ‖w-a‖ ≤ 2*(f.val ‖w‖ + f.val ‖a‖) := by
  rcases (norm_nonneg w).eq_or_lt with he|hh
  · have h₁ := norm_eq_zero.mp he.symm
    have h₂ := norm_le_zero_iff.mp (hw.trans he.ge)
    simp [h₁,h₂,f.zero]
  have hp := f.upper hh (norm_nonneg (w+a))
  have hm := f.upper hh (norm_nonneg (w-a))
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  linarith only [hp,hm,f.smaller (norm_nonneg _) hw]

theorem symmetric (w a : E) :
    f.val ‖w+a‖ + f.val ‖w-a‖ ≤ 2*(f.val ‖w‖ + f.val ‖a‖) := by
  rcases le_total ‖a‖ ‖w‖ with h|h
  · exact f.small_shift w a h
  · rw [add_comm w a,norm_sub_rev,add_comm (f.val ‖w‖)]
    exact f.small_shift a w h

/-- The two tests may lie in different frames. Transport of the samples
and opposite perturbations is needed only at the level of norms. -/
theorem signed {v w : E} (y z a b : E) (hv : ‖v‖ = ‖w‖)
    (hc : 1 ≤ c)
    (hc' : ‖v+c • a‖ = ‖w-c • b‖) :
    c * (2*⟪f.test y,a⟫ + 2*⟪f.test z,b⟫) ≤
      f.loss v y + f.loss w z + 2*c^2 * f.val ‖b‖ := by
  have hi := f.perturb v y (c • a)
  have hj := f.perturb w z (c • b)
  rw [real_inner_smul_right,hc',hv] at hi
  rw [real_inner_smul_right] at hj
  have hs := f.symmetric w (c • b)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hc)] at hs
  linarith only [hi,hj,hs,f.scale (norm_nonneg b) hc]

/-- The linear tail agrees to first order with the quadratic below t. -/
def huber (t x : ℝ) := x^2 - max (x-t) 0 ^ 2

theorem huber_low {t : ℝ} (h : x ≤ t) : huber t x = x^2 := by
  simp [huber,max_eq_right (sub_nonpos.mpr h)]

theorem huber_high {t : ℝ} (h : t ≤ x) : huber t x = 2*t*x-t^2 := by
  rw [huber,max_eq_left (sub_nonneg.mpr h)]
  ring

theorem huber_bounds {t : ℝ} (ht : 0 ≤ t) :
    x * min x t ≤ huber t x ∧ huber t x ≤ 2*x*min x t := by
  rcases le_total x t with h|h
  · rw [huber_low h,min_eq_left h]
    constructor <;> nlinarith
  · rw [huber_high h,min_eq_right h]
    constructor <;> nlinarith

private theorem huber_support {t a : ℝ} (h : a ≤ t) :
    2*a*x-a^2 ≤ huber t x := by
  rcases le_total x t with h'|h'
  · rw [huber_low h']
    linarith only [sq_nonneg (x-a)]
  · rw [huber_high h']
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*x-t-a by linarith)]

def clipped (t : ℝ) (ht : 0 ≤ t) : RadialCost where
  val := huber t
  weight x := min x t / x
  zero := by rw [huber_low ht]; ring
  positive hx := div_nonneg (le_min hx ht) hx
  lower := by
    intro x y hx hy
    have hh : min x t / x * x = min x t := by
      rcases hx.eq_or_lt with he|h
      · subst x
        simp [min_eq_left ht]
      · exact div_mul_cancel₀ _ h.ne'
    rw [mul_assoc 2,hh]
    have hi := huber_support (x := y) (min_le_right x t)
    rcases le_total x t with h|h
    · rw [min_eq_left h] at hi ⊢
      rw [huber_low h]
      linarith
    · rw [min_eq_right h] at hi ⊢
      rw [huber_high h]
      linarith
  upper := by
    intro x y hx hy
    rcases le_total x t with h|h
    · rw [huber_low h,min_eq_left h,div_self hx.ne']
      unfold huber
      linarith only [sq_nonneg (max (y-t) 0)]
    · rw [huber_high h,min_eq_right h]
      apply le_of_mul_le_mul_left _ hx
      rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hx.ne']
      rcases le_total y t with h'|h'
      · rw [huber_low h']
        linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t*x-y^2 by nlinarith)]
      · rw [huber_high h']
        linarith only [mul_nonneg ht (sq_nonneg (x-y))]

private theorem power_lower {p : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hy : 0 ≤ y) :
    x^p + 2 * (p/2 * x^p / x^2) * x * (y-x) ≤ y^p := by
  have he := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le]) hp
  rw [add_sub_cancel, Real.div_rpow hy hx.le] at he
  refine le_trans (le_of_eq ?_) ((le_div_iff₀ (by positivity)).mp he)
  field_simp

private theorem power_upper {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hx : 0 < x) (hy : 0 ≤ y) :
    y^p ≤ x^p + (p/2 * x^p / x^2) * (y^2 - x^2) := by
  have he := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ (y/x)^2-1 by linarith only [sq_nonneg (y/x)])
    (show 0 ≤ p/2 by linarith) (show p/2 ≤ 1 by linarith)
  rw [add_sub_cancel,← Real.rpow_natCast_mul (div_nonneg hy hx.le),
      show (↑(2:ℕ) : ℝ) * (p/2) = p by push_cast; ring,Real.div_rpow hy hx.le] at he
  refine ((div_le_iff₀ (by positivity)).mp he).trans (le_of_eq ?_)
  field_simp

/-- All powers from the linear cost to the quadratic cost. -/
def power (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) : RadialCost where
  val x := x^p
  weight x := p/2 * x^p / x^2
  zero := Real.zero_rpow (by linarith)
  positive := by
    intro x hx
    have hp0 : 0 ≤ p := by linarith
    positivity
  lower := by
    intro x y hx hy
    rcases hx.eq_or_lt with he|h
    · subst x
      simp only [Real.zero_rpow (show p ≠ 0 by linarith),mul_zero,zero_mul,add_zero]
      exact Real.rpow_nonneg hy _
    · exact power_lower hp h hy
  upper := power_upper hp hp'

end RadialCost
end Mettapedia.Analysis
