import Mettapedia.Analysis.SparseDisk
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
the contraction. The general estimate in `Mettapedia.Analysis.SparseDisk`
uses the given length fraction. The constants here specialize it to the
periodic continuation criterion.

The analytic disk and its bound are explicit hypotheses. Constructing
them from an actual Navier--Stokes evolution, at its critical radius,
is a separate PDE obligation. This module does not prove that arbitrary
fluid histories have critical-scale sparseness.
-/

set_option autoImplicit false

noncomputable section

namespace MettapediaNS.SparsenessAnalyticContraction

open Complex InnerProductSpace MeasureTheory Metric Set Mettapedia.Analysis

/-- The real slice of a signed component has a small super-level set. -/
def LineSparse (f : ℝ → ℝ) (level δ r : ℝ) : Prop :=
  volume {x | x ∈ Ioo (-r) r ∧ level < f x} ≤ ENNReal.ofReal (2 * r * δ)

/-- Sparseness gives a low point strictly inside the analytic radius. -/
theorem exists_low_point_of_lineSparse {f : ℝ → ℝ} {level δ r : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hδ' : δ < 15 / 16)
    (hs : LineSparse f level δ r) :
    ∃ x ∈ Ioo (-(15 / 16 * r)) (15 / 16 * r), f x ≤ level := by
  exact exists_le_of_superlevel_volume_le hr hδ hδ' (by norm_num) hs

/-- A quantitative Harnack estimate with a fixed interior margin. -/
theorem harmonic_le_thirtyOne_mul_center {g : ℂ → ℝ} {r : ℝ} {z : ℂ}
    (hr : 0 < r) (hg : HarmonicOnNhd g (closedBall 0 r))
    (hpos : ∀ w ∈ closedBall (0 : ℂ) r, 0 ≤ g w)
    (hz : ‖z‖ ≤ 15 / 16 * r) : g z ≤ 31 * g 0 := by
  have hc : HarmonicContOnCl g (ball 0 r) :=
    .mk_ball (hg.mono ball_subset_closedBall) hg.continuousOn
  have h := harmonic_le_mul_center_of_norm_le hr (by norm_num : (15 : ℝ) / 16 < 1)
    hc (fun w hw => hpos w (sphere_subset_closedBall hw)) (z := z) (by rwa [sub_zero])
  linarith only [h]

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
  have hg : HarmonicOnNhd (fun w => (f w).re) (closedBall 0 r) :=
    fun w hw => (hf w hw).harmonicAt_re
  have hc : HarmonicContOnCl (fun w => (f w).re) (ball 0 r) :=
    .mk_ball (hg.mono ball_subset_closedBall) hg.continuousOn
  have h := harmonic_center_deficit_of_sparse (γ := Complex.ofReal) (a := A / 2)
    hr hδ (hδ'.trans (by norm_num)) hc
    (fun w hw => (Complex.re_le_norm _).trans (hb w (sphere_subset_closedBall hw)))
    (by intro x _; simp) hs
  have h₀ := (Complex.re_le_norm _).trans (hb 0 (mem_closedBall_self hr.le))
  have hslack := mul_nonneg (sub_nonneg.mpr hδ'.le)
    (show 0 ≤ (65 / 64 * A - A / 2) + (65 / 64 * A - (f 0).re) by linarith only [hA, h₀])
  linarith only [h, hslack]

end MettapediaNS.SparsenessAnalyticContraction
