import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Analytic contraction from sparse signed components

This is a nonsharp version of the analytic step in Bradshaw, Farhat and
Grujic, *An algebraic reduction of the scaling gap in the Navier--Stokes
regularity problem*, arXiv:1704.05546, Theorem 19. A sparse real slice
supplies a low point, and the ordinary Poisson/Harnack estimate supplies
the contraction. The constants are retuned; no sharp harmonic-measure
estimate is imported as an axiom.

The analytic disk and its bound are explicit hypotheses. Constructing
them from an actual Navier--Stokes evolution, at its critical radius,
is a separate PDE obligation. This module does not prove that arbitrary
fluid histories have critical-scale sparseness.
-/

set_option autoImplicit false

noncomputable section

namespace MettapediaNS.SparsenessAnalyticContraction

open Complex InnerProductSpace MeasureTheory Metric Real Set

/-- The real slice of a signed component has a small super-level set. -/
def LineSparse (f : ℝ → ℝ) (level δ r : ℝ) : Prop :=
  volume {x | x ∈ Ioo (-r) r ∧ level < f x} ≤ ENNReal.ofReal (2 * r * δ)

/-- Sparseness gives a low point strictly inside the analytic radius. -/
theorem exists_low_point_of_lineSparse {f : ℝ → ℝ} {level δ r : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hδ' : δ < 15 / 16)
    (hs : LineSparse f level δ r) :
    ∃ x ∈ Ioo (-(15 / 16 * r)) (15 / 16 * r), f x ≤ level := by
  by_contra h
  have hsub : Ioo (-(15 / 16 * r)) (15 / 16 * r) ⊆
      {x | x ∈ Ioo (-r) r ∧ level < f x} := by
    intro x hx
    refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    have hn : ¬ f x ≤ level := fun hf ↦ h ⟨x, hx, hf⟩
    exact lt_of_not_ge hn
  have hm := (measure_mono hsub).trans hs
  rw [Real.volume_Ioo] at hm
  have hright : 0 ≤ 2 * r * δ := by positivity
  have hm' := (ENNReal.ofReal_le_ofReal_iff hright).mp hm
  nlinarith

/-- A quantitative Harnack estimate with a fixed interior margin. -/
theorem harmonic_le_thirtyOne_mul_center {g : ℂ → ℝ} {r : ℝ} {z : ℂ}
    (hr : 0 < r) (hg : HarmonicOnNhd g (closedBall 0 r))
    (hpos : ∀ w ∈ closedBall (0 : ℂ) r, 0 ≤ g w)
    (hz : ‖z‖ ≤ 15 / 16 * r) : g z ≤ 31 * g 0 := by
  have hz' : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    linarith
  have hden : 0 < r - ‖z‖ := by
    have := norm_nonneg z
    linarith
  have hratio : (r + ‖z‖) / (r - ‖z‖) ≤ 31 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  let k : ℂ → ℝ := fun w ↦ ((w + z) / (w - z)).re
  have hk : ContinuousOn k (sphere (0 : ℂ) r) := by
    have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
      intro w hw heq
      have he : w = z := sub_eq_zero.mp heq
      have hw' : ‖w‖ = r := by simpa using hw
      rw [he] at hw'
      linarith
    exact Complex.continuous_re.comp_continuousOn
      ((continuous_id.add continuous_const).continuousOn.div
        (continuous_id.sub continuous_const).continuousOn hne)
  have hkg : CircleIntegrable (fun w ↦ k w * g w) 0 r := by
    apply ContinuousOn.circleIntegrable'
    rw [abs_of_pos hr]
    exact fun w hw ↦ (hk w hw).mul
      ((hg.continuousOn.mono sphere_subset_closedBall) w hw)
  have h31 : CircleIntegrable (fun w ↦ 31 * g w) 0 r := by
    apply ContinuousOn.circleIntegrable'
    rw [abs_of_pos hr]
    exact fun w hw ↦ continuousWithinAt_const.mul
      ((hg.continuousOn.mono sphere_subset_closedBall) w hw)
  have hcmp : circleAverage (fun w ↦ k w * g w) 0 r ≤
      circleAverage (fun w ↦ 31 * g w) 0 r := by
    apply circleAverage_mono hkg h31
    intro w hw
    have hw' : w ∈ sphere (0 : ℂ) r := by simpa [abs_of_pos hr] using hw
    have hkw : k w ≤ 31 := by
      have h := re_herglotzRieszKernel_le hw' hz'
      simp only [sub_zero] at h
      exact h.trans hratio
    exact mul_le_mul_of_nonneg_right hkw (hpos w (sphere_subset_closedBall hw'))
  have havg := hg.circleAverage_re_herglotzRieszKernel_smul hz'
  have hleft : circleAverage (fun w ↦ k w * g w) 0 r = g z := by
    convert havg using 1
    congr 1
    ext w
    simp [k, herglotzRieszKernel, Function.comp_def, smul_eq_mul]
  have hmean : circleAverage g 0 r = g 0 := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    simpa only [abs_of_pos hr] using hg
  have hright : circleAverage (fun w ↦ 31 * g w) 0 r = 31 * g 0 := by
    calc
      _ = 31 * circleAverage g 0 r := by
        simpa only [smul_eq_mul] using
          (circleAverage_fun_smul (a := (31 : ℝ)) (f := g) (c := 0) (R := r))
      _ = _ := by rw [hmean]
  rwa [hleft, hright] at hcmp

/-- A low value on a sparse signed-component slice forces a strict drop
at the disk center. The constants are deliberately rational and nonsharp. -/
theorem analytic_component_contraction {f : ℂ → ℂ} {r A : ℝ} {x : ℝ}
    (hr : 0 < r) (_hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ (65 / 64) * A)
    (hx : |x| ≤ 15 / 16 * r) (hlow : (f x).re ≤ A / 2) :
    (f 0).re ≤ (991 / 992) * A := by
  let g : ℂ → ℝ := fun z ↦ (65 / 64) * A - (f z).re
  have hg : HarmonicOnNhd g (closedBall (0 : ℂ) r) := by
    intro z hz
    exact (harmonicAt_const _).sub ((hf z hz).harmonicAt_re)
  have hpos : ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ g z := by
    intro z hz
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb z hz))
  have hx' : ‖(x : ℂ)‖ ≤ 15 / 16 * r := by simpa using hx
  have h := harmonic_le_thirtyOne_mul_center hr hg hpos hx'
  dsimp [g] at h
  linarith

/-- A retuned sparse-slice analytic criterion, using actual Lebesgue measure. -/
theorem analytic_component_contraction_of_sparse {f : ℂ → ℂ} {r A δ : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hδ' : δ < 15 / 16)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ (65 / 64) * A)
    (hs : LineSparse (fun x ↦ (f x).re) (A / 2) δ r) :
    (f 0).re ≤ (991 / 992) * A := by
  obtain ⟨x, hx, hl⟩ := exists_low_point_of_lineSparse hr hδ hδ' hs
  apply analytic_component_contraction hr hA hf hb _ hl
  exact (abs_lt.mpr hx).le

end MettapediaNS.SparsenessAnalyticContraction
