import Mettapedia.Analysis.HolomorphicDiskBounds
import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# A local analytic factor of a positive periodic symbol

A uniformly bounded holomorphic germ whose real value is at least `2*q`
has a holomorphic square-root factor after subtracting `q`, on an explicit
smaller disc. This is a scalar factorization: positivity of a matrix only
on a constrained range does not supply its hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Metric
namespace Mettapedia.Analysis.PositiveFourierFactor

lemma sqrt_sq (z : ℂ) : (Complex.sqrt z)^2 = z := by
  rw [Complex.sqrt, ←Complex.cpow_mul_nat]
  norm_num

lemma norm_sqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have h := congrArg norm (sqrt_sq z)
  rw [norm_pow] at h
  rw [←h, Real.sqrt_sq (norm_nonneg _)]

/-- The factor radius is chosen before the germ. -/
def radius (R M q : ℝ) : ℝ := HolomorphicDiskBounds.nonzeroRadius R M q

lemma radius_pos {R M q : ℝ} (hR : 0<R) (hM : 0<M) (hq : 0<q) :
    0<radius R M q := HolomorphicDiskBounds.nonzeroRadius_pos hR hM hq

lemma radius_le_half (R M q : ℝ) : radius R M q ≤ R/2 :=
  HolomorphicDiskBounds.nonzeroRadius_le_half R M q

theorem real_part_lower (f : ℂ → ℂ) {R M q : ℝ} (hR : 0<R) (hM : 0<M) (hq : 0<q)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀ z, ‖z‖≤R → ‖f z‖≤M)
    (hzero : 2*q≤(f 0).re) {z : ℂ} (hz : ‖z‖≤radius R M q) :
    q/2≤(f z-(q:ℂ)).re := by
  have hv := HolomorphicDiskBounds.variation_bound f hR hf hb
    (hz.trans (radius_le_half R M q))
  have hbound : ‖z‖≤q*R/(8*M) := hz.trans (min_le_right _ _)
  have hc : 0≤4*M/R := by positivity
  have he : (4*M/R)*(q*R/(8*M)) = q/2 := by field_simp; ring
  have hv' : ‖f z-f 0‖≤q/2 := hv.trans
    ((mul_le_mul_of_nonneg_left hbound hc).trans_eq he)
  have hr := Complex.re_le_norm (f 0-f z)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re]
  simp only [Complex.sub_re] at hr
  linarith

theorem differentiableOn_factor (f : ℂ → ℂ) {R M q : ℝ}
    (hR : 0<R) (hM : 0<M) (hq : 0<q)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀ z, ‖z‖≤R → ‖f z‖≤M)
    (hzero : 2*q≤(f 0).re) :
    DifferentiableOn ℂ (fun z => Complex.sqrt (f z-(q:ℂ))) (ball 0 (radius R M q)) := by
  have hs : ball (0:ℂ) (radius R M q) ⊆ ball 0 R :=
    ball_subset_ball ((radius_le_half R M q).trans (by linarith))
  apply Complex.differentiableOn_sqrt.comp ((hf.mono hs).sub_const (q:ℂ))
  intro z hz
  left
  exact lt_of_lt_of_le (by positivity : (0:ℝ)<q/2)
    (real_part_lower f hR hM hq hf hb hzero
      (show ‖z‖≤radius R M q from (by simpa only [mem_ball,dist_zero_right] using hz : ‖z‖<radius R M q).le))

theorem factor_norm_le (f : ℂ → ℂ) {R M q : ℝ}
    (hR : 0<R) (hq : 0≤q) (hb : ∀ z, ‖z‖≤R → ‖f z‖≤M)
    {z : ℂ} (hz : ‖z‖≤radius R M q) :
    ‖Complex.sqrt (f z-(q:ℂ))‖≤Real.sqrt (M+q) := by
  rw [norm_sqrt]
  apply Real.sqrt_le_sqrt
  calc
    _≤‖f z‖+‖(q:ℂ)‖ := norm_sub_le _ _
    _≤M+q := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
      exact add_le_add (hb z (hz.trans ((radius_le_half R M q).trans (by linarith)))) le_rfl

#print axioms differentiableOn_factor
#print axioms factor_norm_le
end Mettapedia.Analysis.PositiveFourierFactor
