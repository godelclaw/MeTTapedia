import Mettapedia.Analysis.SupportingParabola
import Mathlib.Probability.Moments.Tilted

/-!
# Comparing fluctuations under two exponential tilts

For a contrast of two log partition functions, a supporting parabola
forces a positive variance difference and an inequality for all centered
log moment generating functions in the comparison interval. A multiplier
on the first log allows comparison with independent copies on that side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace Mettapedia.ProbabilityTheory.CumulantComparison

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {X : Ω → ℝ} {Y : Ξ → ℝ}
    {a r w δ L g k : ℝ}

/-- Log moment generating function after tilting by t and centering in that law. -/
def centered (X : Ω → ℝ) (μ : Measure Ω) (t h : ℝ) : ℝ :=
  let m := μ.tilted (fun x => t * X x)
  cgf (fun x => X x - ∫ u, X u ∂m) m h

private theorem mem (hX : integrableExpSet X μ = univ) (t : ℝ) :
    t ∈ interior (integrableExpSet X μ) := by simp [hX]

theorem centered_eq [IsProbabilityMeasure μ] (hX : integrableExpSet X μ = univ)
    (t h : ℝ) :
    centered X μ t h = cgf X μ (t+h) - cgf X μ t - h * deriv (cgf X μ) t := by
  let m := deriv (cgf X μ) t
  have hp (s : ℝ) : 0 < mgf X μ s := mgf_pos (show s ∈ integrableExpSet X μ by simp [hX])
  unfold centered
  dsimp only
  rw [integral_tilted_mul_self (mem hX t)]
  have he : mgf (fun x => X x - m) (μ.tilted (t * X ·)) h =
      mgf X μ (t+h) / mgf X μ t / exp (h*m) := by
    unfold mgf
    rw [integral_tilted_mul_eq_mgf, ← integral_div, ← integral_div]
    congr 1
    ext x
    rw [smul_eq_mul, add_mul, mul_sub, exp_add, exp_sub]
    unfold mgf
    ring
  change log (mgf (fun x => X x - m) _ h) = _
  rw [he, Real.log_div (div_pos (hp _) (hp _)).ne' (exp_pos _).ne',
    Real.log_div (hp _).ne' (hp _).ne', log_exp]
  rfl

/-- The factor k can count independent copies or be an arbitrary real weight. -/
def contrast (k : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (Y : Ξ → ℝ) (ν : Measure Ξ) (t : ℝ) : ℝ :=
  k * cgf X μ t - cgf Y ν t

private theorem smooth (hX : integrableExpSet X μ = univ) : ContDiff ℝ 2 (cgf X μ) :=
  contDiff_iff_contDiffAt.mpr fun x => (analyticAt_cgf (mem hX x)).contDiffAt

theorem deriv_contrast (hX : integrableExpSet X μ = univ)
    (hY : integrableExpSet Y ν = univ) (k t : ℝ) :
    deriv (contrast k X μ Y ν) t = k * deriv (cgf X μ) t - deriv (cgf Y ν) t :=
  ((((analyticAt_cgf (mem hX t)).differentiableAt.hasDerivAt).const_mul k).sub
    (analyticAt_cgf (mem hY t)).differentiableAt.hasDerivAt).deriv

theorem second_contrast (hX : integrableExpSet X μ = univ)
    (hY : integrableExpSet Y ν = univ) (k t : ℝ) :
    deriv (deriv (contrast k X μ Y ν)) t =
      k * Var[X; μ.tilted (t * X ·)] - Var[Y; ν.tilted (t * Y ·)] := by
  rw [variance_tilted_mul (mem hX t), variance_tilted_mul (mem hY t)]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hx := ((smooth hX).contDiffAt (x := t) |>.derivWithin (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have hy := ((smooth hY).contDiffAt (x := t) |>.derivWithin (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  rw [show deriv (contrast k X μ Y ν) = _ from funext (deriv_contrast hX hY k)]
  exact ((hx.hasDerivAt.const_mul k).sub hy.hasDerivAt).deriv

theorem centered_contrast [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX : integrableExpSet X μ = univ) (hY : integrableExpSet Y ν = univ) (k t h : ℝ) :
    k * centered X μ t h - centered Y ν t h =
      contrast k X μ Y ν (t+h) - contrast k X μ Y ν t - h * deriv (contrast k X μ Y ν) t := by
  rw [centered_eq hX, centered_eq hY, deriv_contrast hX hY]
  unfold contrast
  ring

/-- A small positive mean difference at a coupling where the variance
difference is large. The inequalities between centered laws hold for
every shift staying in the stated intervals, in both directions. -/
theorem exists_tilt [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX : integrableExpSet X μ = univ) (hY : integrableExpSet Y ν = univ)
    (hw : 0 < w) (hwr : w ≤ r) (hL : 0 < L) (h : L*w = δ)
    (floor : ∀ y ∈ Icc (a-r) (a+r), g - δ*w/8 ≤ contrast k X μ Y ν y)
    (near : ∃ t ∈ Icc (a-w/8) (a+w/8), contrast k X μ Y ν t ≤ g + δ*w/8)
    (high : ∀ y ∈ Icc (a+w/2) (a+r), g + 4*δ*r ≤ contrast k X μ Y ν y) :
    ∃ t ∈ Ioo (a-w/2) (a+w/2), contrast k X μ Y ν t ∈ Icc (g-δ*w/8) (g+2*δ*w) ∧
      k * (∫ x, X x ∂μ.tilted (t * X ·)) - (∫ y, Y y ∂ν.tilted (t * Y ·)) ∈
        Icc (3*δ/2) (5*δ/2) ∧
      L ≤ k * Var[X; μ.tilted (t * X ·)] - Var[Y; ν.tilted (t * Y ·)] ∧
      (∀ s : ℝ, t+s ∈ Icc (a-r) (a+r) → centered Y ν t s ≤ k * centered X μ t s) ∧
      (∀ s : ℝ, t+s ∈ Icc (a-w) (a+w) → L/2*s^2 ≤ k * centered X μ t s - centered Y ν t s) := by
  have hc : ContDiff ℝ 2 (contrast k X μ Y ν) :=
    (contDiff_const.mul (smooth hX)).sub (smooth hY)
  obtain ⟨t,ht,hg,hs,hv,hl,hq⟩ :=
    Analysis.SupportingParabola.exists_contact hc hw hwr hL h floor near high
  refine ⟨t,ht,hg,?_,?_,?_,?_⟩
  · rw [integral_tilted_mul_self (mem hX t), integral_tilted_mul_self (mem hY t),
      ← deriv_contrast hX hY]
    exact hs
  · rwa [← second_contrast hX hY]
  · intro s hts
    rw [← sub_nonneg, centered_contrast hX hY]
    linarith only [hl _ hts]
  · intro s hts
    rw [centered_contrast hX hY]
    linarith only [hq _ hts]

end Mettapedia.ProbabilityTheory.CumulantComparison
