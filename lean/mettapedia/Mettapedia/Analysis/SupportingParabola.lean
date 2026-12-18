import Mettapedia.Analysis.SecondDerivative

/-!
# A supporting parabola at a small positive slope

A twice differentiable function nearly attains its lower bound near a given
point and is higher to the right. Sliding a quadratic with a prescribed
curvature up from below forces an interior contact. The tangent line there
continues to support the function on the larger interval. No convexity
assumption on the function is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.SupportingParabola

open Set

variable {f : ℝ → ℝ} {a r w δ L g : ℝ}

private def p (a δ L x : ℝ) : ℝ := 2*δ*(x-a) + L/2*(x-a)^2

private theorem dp (a δ L x : ℝ) :
    HasDerivAt (p a δ L) (2*δ + L*(x-a)) x := by
  have h := (hasDerivAt_id' x).sub_const a
  convert! (h.const_mul (2*δ)).add ((h.fun_pow 2).const_mul (L/2)) using 1
  norm_num
  ring

private theorem contact {x : ℝ} (hf : ContDiff ℝ 2 f)
    (hx : IsLocalMin (fun y => f y - p a δ L y) x) :
    deriv f x = 2*δ + L*(x-a) ∧ L ≤ deriv (deriv f) x := by
  have hd := hf.differentiable (by norm_num)
  have he : deriv (fun y => f y - p a δ L y) =
      fun y => deriv f y - (2*δ + L*(y-a)) :=
    funext fun y => ((hd y).hasDerivAt.sub (dp a δ L y)).deriv
  have h₂ := second_derivative_nonneg_of_isLocalMin hx
    ((hd x).continuousAt.sub (dp a δ L x).continuousAt)
  have h₃ := (hf.contDiffAt (x := x) |>.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₄ := ((((hasDerivAt_id' x).sub_const a).const_mul L).const_add (2*δ))
  rw [he, (h₃.hasDerivAt.fun_sub h₄).deriv] at h₂
  exact ⟨sub_eq_zero.mp (hx.hasDerivAt_eq_zero
    ((hd x).hasDerivAt.sub (dp a δ L x))), by simpa using h₂⟩

private theorem left (hw : 0 < w) (hL : 0 < L) (h : L*w = δ)
    {x : ℝ} (hl : a-w ≤ x) (hu : x ≤ a-w/2) : p a δ L x ≤ -3*δ*w/4 := by
  have hd : 0 < δ := h ▸ mul_pos hL hw
  have h₁ := mul_le_mul_of_nonneg_left (show a-x ≤ w by linarith) hL.le
  rw [h] at h₁
  unfold p
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a-x by linarith),
    mul_le_mul_of_nonneg_left (show w/2 ≤ a-x by linarith) hd.le]

private theorem upper (hL : 0 < L) (h : L*w = δ)
    {x : ℝ} (hx : x ∈ Icc (a-w) (a+w)) : p a δ L x ≤ 5*δ*w/2 := by
  obtain ⟨hx,hy⟩ := hx
  rw [← h]
  unfold p
  linarith only [mul_le_mul_of_nonneg_left
    (show (x-a)^2 ≤ w^2 by nlinarith) hL.le,
    mul_le_mul_of_nonneg_left (show x-a ≤ w by linarith)
      (mul_nonneg hL.le (show 0 ≤ w by linarith))]

/-- At the contact the slope is between 3δ/2 and 5δ/2 and the curvature
is at least L. The quadratic lower bound holds across the inner interval
of radius w and the affine lower bound extends to radius r. -/
theorem exists_contact (hf : ContDiff ℝ 2 f)
    (hw : 0 < w) (hwr : w ≤ r) (hL : 0 < L) (h : L*w = δ)
    (floor : ∀ y ∈ Icc (a-r) (a+r), g - δ*w/8 ≤ f y)
    (near : ∃ t ∈ Icc (a-w/8) (a+w/8), f t ≤ g + δ*w/8)
    (high : ∀ y ∈ Icc (a+w/2) (a+r), g + 4*δ*r ≤ f y) :
    ∃ x ∈ Ioo (a-w/2) (a+w/2), f x ∈ Icc (g-δ*w/8) (g+2*δ*w) ∧
      deriv f x ∈ Icc (3*δ/2) (5*δ/2) ∧ L ≤ deriv (deriv f) x ∧
      (∀ y ∈ Icc (a-r) (a+r), f x + deriv f x * (y-x) ≤ f y) ∧
      (∀ y ∈ Icc (a-w) (a+w), f x + deriv f x * (y-x) + L/2*(y-x)^2 ≤ f y) := by
  have hd : 0 < δ := h ▸ mul_pos hL hw
  have hdw := mul_pos hd hw
  have hw' := mul_le_mul_of_nonneg_left hwr hd.le
  obtain ⟨t,⟨ht,ht'⟩,htf⟩ := near
  have hc : Continuous (fun y => f y - p a δ L y) :=
    hf.continuous.sub (continuous_iff_continuousAt.mpr fun y => (dp a δ L y).continuousAt)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (a-w) (a+w)).Nonempty from ⟨a,by constructor <;> linarith⟩) hc.continuousOn
  have hm : f x - p a δ L x ≤ g + 3*δ*w/8 := by
    refine (hmin (show t ∈ Icc (a-w) (a+w) by constructor <;> linarith)).trans ?_
    unfold p
    linarith only [htf, mul_le_mul_of_nonneg_left ht hd.le, mul_nonneg hL.le (sq_nonneg (t-a))]
  have hl := floor x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have lo : a-w/2 < x := by
    by_contra! hle
    linarith only [left hw hL h hx.1 hle, hm, hl, hdw]
  have hi : x < a+w/2 := by
    by_contra! hle
    have hu := high x ⟨hle, by linarith [hx.2]⟩
    linarith only [upper hL h hx, hm, hu, hw', hdw]
  obtain ⟨he,h₂⟩ := contact hf (hmin.isLocalMin (Icc_mem_nhds (by linarith) (by linarith)))
  have hs : deriv f x ∈ Icc (3*δ/2) (5*δ/2) := by
    constructor <;> linarith only [he, h, mul_le_mul_of_nonneg_left lo.le hL.le,
      mul_le_mul_of_nonneg_left hi.le hL.le]
  have local_bound (y : ℝ) (hy : y ∈ Icc (a-w) (a+w)) :
      f x + deriv f x * (y-x) + L/2*(y-x)^2 ≤ f y := by
    rw [he]
    have hy' : f x - p a δ L x ≤ f y - p a δ L y := hmin hy
    unfold p at hy'
    linarith only [hy']
  have ha : f x + deriv f x * (a-x) ≤ g+3*δ*w/8 := by
    rw [he]
    unfold p at hm
    linarith only [hm,mul_nonneg hL.le (sq_nonneg (x-a))]
  have hs' : 0 ≤ deriv f x := by linarith [hs.1]
  have fx : f x ≤ g+2*δ*w := by
    linarith only [ha, mul_le_mul_of_nonneg_left hi.le hs',
      mul_le_mul_of_nonneg_right hs.2 hw.le, hdw]
  refine ⟨x, ⟨lo,hi⟩, ⟨hl,fx⟩, hs, h₂, ?_, local_bound⟩
  intro y hy
  rcases le_total y (a-w) with hy'|hy'
  · linarith only [ha, mul_le_mul_of_nonneg_left hy' hs', floor y hy,
      mul_le_mul_of_nonneg_right hs.1 hw.le, hdw]
  rcases le_total y (a+w) with hy''|hy''
  · exact (le_add_of_nonneg_right (mul_nonneg (half_pos hL).le (sq_nonneg _))).trans
      (local_bound y ⟨hy', hy''⟩)
  · have hu := high y ⟨by linarith, hy.2⟩
    linarith only [ha, mul_le_mul_of_nonneg_left hy.2 hs', hu, hw', hdw,
      mul_le_mul_of_nonneg_right hs.2 (hw.le.trans hwr)]

end Mettapedia.Analysis.SupportingParabola
