import Mettapedia.Analysis.RadialCost

/-!
# Comparing a radial cost at successive spatial scales

The surplus from rescaling can play the role of strict convexity in
the linear tail of a clipped quadratic. Two scalar test radii suffice.
They also cover real powers near two with the exact geometric factor.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

namespace Mettapedia.Analysis.RadialCost

/-- Input cost g, output cost f, area h and multiplier r. -/
structure Comparison (f g : RadialCost) (h r : ℝ) : Prop where
  area : 0 < h
  rate : 0 < r
  dominate : ∀ {u}, 0 ≤ u → f.val (h*u) ≤ h^2 * (r*g.val u)
  test : ∀ {u}, 0 ≤ u → f.val (9/10*(h*u)) + 2/5*f.val (1/2*(h*u)) ≤
    255/256 * (h^2 * (r*g.val u))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : RadialCost} {h r : ℝ}

theorem distant (f : RadialCost) {w z : E} (hz : 2*‖z‖ ≤ ‖w‖) :
    f.val ‖w‖ ≤ f.loss w z + f.val (9/10*‖w‖) + 2/5*f.val (1/2*‖w‖) := by
  have hn := f.loss_nonneg ((9/10 : ℝ) • w) z
  rw [loss,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 9/10),
    inner_sub_right,real_inner_smul_right] at hn
  have hh : ⟪f.test z,w⟫ ≤ 2*f.val (1/2*‖w‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_test]
    have hm := f.slope_le (norm_nonneg z) (show ‖z‖ ≤ 1/2*‖w‖ by linarith)
    linarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg w),
      f.weight_cost (show 0 ≤ 1/2*‖w‖ by positivity)]
  rw [loss,inner_sub_right]
  linarith only [hn,hh]

/-- At each tile either the output pays the higher power, or the loss
and the surplus of the input cost do so. -/
theorem Comparison.sample (T : Comparison f g h r) (z w : E) {d : ℝ} (hd : ‖w‖ ≤ d) :
    ‖w‖ * (h^2 * (r*g.val ‖w‖)) ≤
      8 * (‖z‖*f.val ‖z‖) / h +
      256*d*(f.loss (h • w) z + (h^2 * (r*g.val ‖w‖) - f.val (h*‖w‖))) := by
  have hh := T.area
  have hn := T.dominate (norm_nonneg w)
  have he : ‖h • w‖ = h * ‖w‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  have hw := (norm_nonneg w).trans hd
  rcases le_total (h*‖w‖) (2*‖z‖) with h₁|h₁
  · have hi := (f.mono (mul_nonneg hh.le (norm_nonneg w)) h₁).trans
      (f.scale (norm_nonneg z) (by norm_num : (1:ℝ) ≤ 2))
    have hj : ‖w‖ * f.val (h*‖w‖) ≤ 8*(‖z‖*f.val ‖z‖)/h := by
      rw [le_div_iff₀ hh]
      linarith only [mul_le_mul h₁ hi (f.nonneg (mul_nonneg hh.le (norm_nonneg w)))
        (by positivity)]
    linarith only [hj,mul_nonneg hw (f.loss_nonneg (h • w) z),
      mul_le_mul_of_nonneg_right (show ‖w‖ ≤ 256*d by linarith) (sub_nonneg.mpr hn)]
  · have ht := f.distant (w := h • w) (z := z) (by rwa [he])
    rw [he] at ht
    refine le_trans ?_ (le_add_of_nonneg_left
      (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (f.nonneg (norm_nonneg _))))
        hh.le))
    have hg := mul_nonneg (sq_nonneg h) (mul_nonneg T.rate.le (g.nonneg (norm_nonneg w)))
    linarith only [mul_le_mul_of_nonneg_right hd hg, mul_le_mul_of_nonneg_left ht hw,
        mul_le_mul_of_nonneg_left (T.test (norm_nonneg w)) hw]

private theorem small_power {p : ℝ} (hp : 3/2 ≤ p) {a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (he : a^3 ≤ b^2) : a^p ≤ b := by
  refine (Real.rpow_le_rpow_of_exponent_ge ha ha' hp).trans ?_
  apply le_of_sq_le_sq _ hb
  rw [← Real.rpow_mul_natCast ha.le,show (3:ℝ)/2*↑(2:ℕ) = 3 by norm_num,
      Real.rpow_ofNat]
  exact he

theorem power_comparison {p : ℝ} (hp : 3/2 ≤ p) (hp' : p ≤ 2) (hh : 0 < h) :
    Comparison (power p (by linarith) hp') (power p (by linarith) hp') h (h^(p-2)) := by
  have he {u : ℝ} (hu : 0 ≤ u) : h^2 * (h^(p-2)*u^p) = (h*u)^p := by
    rw [Real.mul_rpow hh.le hu,Real.rpow_sub hh,Real.rpow_two]
    field_simp
  refine ⟨hh,by positivity,fun {_} hu => (he hu).symm.le,?_⟩
  intro u hu
  dsimp only [power]
  have ha := mul_nonneg hh.le hu
  rw [he hu,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9/10) ha,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) ha]
  have hi : (9/10 : ℝ)^p ≤ 854/1000 := small_power hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hj : (1/2 : ℝ)^p ≤ 354/1000 := small_power hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hn := Real.rpow_nonneg ha p
  linarith only [hn,mul_le_mul_of_nonneg_right hi hn,mul_le_mul_of_nonneg_right hj hn]

theorem huber_le_sq (t u : ℝ) : huber t u ≤ u^2 := sub_le_self _ (sq_nonneg _)

theorem huber_gain {t s u : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hst : s ≤ 2*t) (hh : 9 ≤ h) (hu : t ≤ u) :
    huber s (h*u) ≤ h^2 * huber t u / 2 := by
  have hn := ht.trans hu
  have hp : 0 ≤ h := by linarith
  have hi := (huber_bounds (x := h*u) hs).2.trans
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hst) (by positivity))
  have hj := (huber_bounds (x := u) ht).1
  rw [min_eq_right hu] at hj
  linarith only [hi,mul_le_mul_of_nonneg_left hj (sq_nonneg h),
    mul_nonneg (show 0 ≤ h-8 by linarith) (mul_nonneg hp (mul_nonneg hn ht))]

theorem clipped_comparison {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hst : s ≤ 2*t) (hh : 9 ≤ h) :
    Comparison (clipped s hs) (clipped t ht) h 1 := by
  have hp : 0 ≤ h := by linarith
  refine ⟨by linarith,by norm_num,?_,?_⟩
  · intro u hu
    dsimp only [clipped]
    rw [one_mul]
    rcases le_total u t with he|he
    · rw [huber_low he,← mul_pow]
      exact huber_le_sq _ _
    · have h₁ := huber_gain ht hs hst hh he
      linarith only [h₁,show 0 ≤ huber s (h*u) from
        (clipped s hs).nonneg (mul_nonneg hp hu)]
  intro u hu
  rcases le_total u t with he|he
  · dsimp only [clipped]
    rw [huber_low he]
    linarith only [huber_le_sq s (9/10*(h*u)),huber_le_sq s (1/2*(h*u)),sq_nonneg (h*u)]
  · have hn := mul_nonneg hp hu
    have hi := (clipped s hs).mono (by positivity : 0 ≤ 9/10*(h*u))
      (show 9/10*(h*u) ≤ h*u by linarith)
    have hj := (clipped s hs).mono (by positivity : 0 ≤ 1/2*(h*u))
      (show 1/2*(h*u) ≤ h*u by linarith)
    dsimp only [clipped] at hi hj ⊢
    linarith only [hi,hj,huber_gain ht hs hst hh he,
      show 0 ≤ huber s (h*u) from (clipped s hs).nonneg hn]

end Mettapedia.Analysis.RadialCost
