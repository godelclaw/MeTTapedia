-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license; see CIVAxisymmetric-LICENSE.
-- Adapted to the shared Lean version and namespace from:
-- https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Setting/AngularMeanSmooth.lean

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Smoothness of compact-parameter integrals

The coordinate-independent compact-integral part of Armstrong--Vicol's
angular-mean regularity argument is used for the actual local fluid mean
and for smooth division along radial segments. No CIV or CKN solution
predicate is imported by these integration lemmas.
-/

public section

noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCompactIntegral

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] {s : Set H} {x₀ : H}

/-- A function continuous on `ℝ × s`, `s` open, is bounded on `[a, b] × closedBall x₀ ε` for
some closed ball inside `s`. -/
theorem exists_closedBall_subset_bound_of_continuousOn [ProperSpace H] {E : Type}
    [NormedAddCommGroup E] (hs : IsOpen s) (hx₀ : x₀ ∈ s) {G : ℝ × H → E}
    (hG : ContinuousOn G (univ ×ˢ s)) (a b : ℝ) :
    ∃ ε > 0, closedBall x₀ ε ⊆ s ∧
      ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ ε, ‖G (t, x)‖ ≤ M := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hs.mem_nhds hx₀)
  have hsub : closedBall x₀ (ε / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : IsCompact (Icc a b ×ˢ closedBall x₀ (ε / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hG.mono (prod_mono (subset_univ _) hsub))
  exact ⟨ε / 2, half_pos hε, hsub, M, fun t ht x hx => hM (t, x) ⟨ht, hx⟩⟩

/-- The sections `t ↦ G (t, x)`, `x ∈ s`, of a function continuous on `ℝ × s`. -/
theorem continuous_section_of_continuousOn {E : Type} [TopologicalSpace E]
    {G : ℝ × H → E} (hG : ContinuousOn G (univ ×ˢ s)) {x : H} (hx : x ∈ s) :
    Continuous fun t : ℝ => G (t, x) := by
  rw [← continuousOn_univ]
  exact hG.comp (continuous_id.prodMk continuous_const).continuousOn
    fun t _ => ⟨mem_univ _, hx⟩

/-- Continuity of a parametric integral over `Ioc a b` with an integrand jointly continuous on
`ℝ × s`. -/
theorem continuousAt_parametric_integral_Ioc [NormedSpace ℝ H] [ProperSpace H] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : IsOpen s) (hx₀ : x₀ ∈ s) {G : ℝ × H → E}
    (hG : ContinuousOn G (univ ×ˢ s)) (a b : ℝ) :
    ContinuousAt (fun x => ∫ t in Ioc a b, G (t, x)) x₀ := by
  obtain ⟨ε, hε, hsub, M, hM⟩ := exists_closedBall_subset_bound_of_continuousOn hs hx₀ hG a b
  refine continuousAt_of_dominated (μ := volume.restrict (Ioc a b)) (bound := fun _ => M)
    ?_ ?_ ?_ ?_
  · filter_upwards [hs.mem_nhds hx₀] with x hx
    exact (continuous_section_of_continuousOn hG hx).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds x₀ hε] with x hx
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      hM t (Ioc_subset_Icc_self ht) x hx
  · exact integrable_const M
  · refine ae_of_all _ fun t => ?_
    exact (hG.continuousAt ((isOpen_univ.prod hs).mem_nhds ⟨mem_univ _, hx₀⟩)).comp
      (continuous_const.prodMk continuous_id).continuousAt

/-- The partial derivative in the parameter of a function `C¹` on `ℝ × s`, `s` open, is the
composition of its derivative with the inclusion of the parameter factor. -/
theorem fderiv_section_of_contDiffOn [NormedSpace ℝ H] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hs : IsOpen s) {G : ℝ × H → E} (hG : ContDiffOn ℝ 1 G (univ ×ˢ s))
    (t : ℝ) {x : H} (hx : x ∈ s) :
    fderiv ℝ (fun x => G (t, x)) x = (fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ H) :=
  (((hG.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_univ.prod hs).mem_nhds ⟨mem_univ _, hx⟩)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv

/-- The partial derivative in the parameter of a function `C¹` on `ℝ × s`, `s` open, is jointly
continuous there. -/
theorem continuousOn_fderiv_section_of_contDiffOn [NormedSpace ℝ H] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : IsOpen s) {G : ℝ × H → E}
    (hG : ContDiffOn ℝ 1 G (univ ×ˢ s)) :
    ContinuousOn (fun p : ℝ × H => fderiv ℝ (fun x => G (p.1, x)) p.2) (univ ×ˢ s) := by
  refine ContinuousOn.congr ((hG.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hs)
    le_rfl).clm_comp (f := fun _ => ContinuousLinearMap.inr ℝ ℝ H) continuousOn_const) ?_
  rintro ⟨t, x⟩ ⟨-, hx⟩
  exact fderiv_section_of_contDiffOn hs hG t hx

/-- Differentiation under the integral sign for a parametric integral over `Ioc a b` with an
integrand that is `C¹` on `ℝ × s`: the derivative is the integral of the partial derivative
in the parameter. -/
theorem hasFDerivAt_parametric_integral_Ioc [NormedSpace ℝ H] [ProperSpace H] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : IsOpen s) (hx₀ : x₀ ∈ s) {G : ℝ × H → E}
    (hG : ContDiffOn ℝ 1 G (univ ×ˢ s)) (a b : ℝ) :
    HasFDerivAt (fun x => ∫ t in Ioc a b, G (t, x))
      (∫ t in Ioc a b, fderiv ℝ (fun x => G (t, x)) x₀) x₀ := by
  have hopen : IsOpen (univ ×ˢ s : Set (ℝ × H)) := isOpen_univ.prod hs
  have hDcont := continuousOn_fderiv_section_of_contDiffOn hs hG
  have hdiff : ∀ t : ℝ, ∀ x ∈ s, HasFDerivAt (fun x => G (t, x))
      (fderiv ℝ (fun x => G (t, x)) x) x := fun t x hx =>
    (((hG.differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds ⟨mem_univ _, hx⟩)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)).differentiableAt.hasFDerivAt
  obtain ⟨ε, hε, hsub, M, hM⟩ :=
    exists_closedBall_subset_bound_of_continuousOn hs hx₀ hDcont a b
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioc a b))
    (F' := fun x t => fderiv ℝ (fun x => G (t, x)) x) (bound := fun _ => M)
    (closedBall_mem_nhds x₀ hε) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hs.mem_nhds hx₀] with x hx
    exact (continuous_section_of_continuousOn hG.continuousOn hx).aestronglyMeasurable
  · exact (continuous_section_of_continuousOn hG.continuousOn hx₀).integrableOn_Ioc
  · exact (continuous_section_of_continuousOn hDcont hx₀).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x hx =>
      hM t (Ioc_subset_Icc_self ht) x hx
  · exact integrable_const M
  · exact ae_of_all _ fun t x hx => hdiff t x (hsub hx)

/-- A parametric integral over `Ioc a b` with an integrand jointly `C^n` on `ℝ × s`, `n : ℕ`,
is `C^n` on `s`. -/
theorem contDiffOn_parametric_integral_Ioc_nat [NormedSpace ℝ H] [ProperSpace H] (hs : IsOpen s)
    (a b : ℝ) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × H → E},
      ContDiffOn ℝ n G (univ ×ˢ s) → ContDiffOn ℝ n (fun x => ∫ t in Ioc a b, G (t, x)) s := by
  induction n with
  | zero =>
    intro E _ _ G hG
    rw [Nat.cast_zero, contDiffOn_zero] at hG ⊢
    exact fun x hx => (continuousAt_parametric_integral_Ioc hs hx hG a b).continuousWithinAt
  | succ n ih =>
    intro E _ _ G hG
    have hopen : IsOpen (univ ×ˢ s : Set (ℝ × H)) := isOpen_univ.prod hs
    rw [Nat.cast_add, Nat.cast_one] at hG ⊢
    have hG1 : ContDiffOn ℝ 1 G (univ ×ˢ s) := hG.of_le le_add_self
    have hderiv : ∀ x ∈ s, HasFDerivAt (fun x => ∫ t in Ioc a b, G (t, x))
        (∫ t in Ioc a b, fderiv ℝ (fun x => G (t, x)) x) x :=
      fun x hx => hasFDerivAt_parametric_integral_Ioc hs hx hG1 a b
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hD : ContDiffOn ℝ n
        (fun p : ℝ × H => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ H)) (univ ×ˢ s) :=
      ContDiffOn.clm_comp (hG.fderiv_of_isOpen hopen le_rfl) contDiffOn_const
    refine (ih hD).congr fun x hx => ?_
    rw [(hderiv x hx).fderiv]
    congr 1
    funext t
    exact fderiv_section_of_contDiffOn hs hG1 t hx

/-- A parametric integral over `Ioc a b` with an integrand jointly `C^n` on `ℝ × s` is `C^n`
on `s`. -/
theorem contDiffOn_parametric_integral_Ioc [NormedSpace ℝ H] [ProperSpace H] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : IsOpen s) (a b : ℝ) (n : ℕ∞) {G : ℝ × H → E}
    (hG : ContDiffOn ℝ n G (univ ×ˢ s)) :
    ContDiffOn ℝ n (fun x => ∫ t in Ioc a b, G (t, x)) s := by
  induction n using ENat.recTopCoe with
  | top =>
    rw [contDiffOn_infty] at hG ⊢
    exact fun m => contDiffOn_parametric_integral_Ioc_nat hs a b m (hG m)
  | coe m =>
    rw [WithTop.coe_natCast] at hG ⊢
    exact contDiffOn_parametric_integral_Ioc_nat hs a b m hG

/-- A parametric interval integral `x ↦ ∫ t in a..b, G (t, x)`, `a ≤ b`, with an integrand
jointly `C^n` on `ℝ × s` is `C^n` on `s`. -/
theorem contDiffOn_parametric_intervalIntegral [NormedSpace ℝ H] [ProperSpace H] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : IsOpen s) {a b : ℝ} (hab : a ≤ b) (n : ℕ∞)
    {G : ℝ × H → E} (hG : ContDiffOn ℝ n G (univ ×ˢ s)) :
    ContDiffOn ℝ n (fun x => ∫ t in a..b, G (t, x)) s := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact contDiffOn_parametric_integral_Ioc hs a b n hG


end Mettapedia.FluidDynamics.NavierStokes.CIVCompactIntegral
