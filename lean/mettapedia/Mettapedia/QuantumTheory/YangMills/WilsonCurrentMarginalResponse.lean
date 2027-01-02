/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentStationaryResponse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Stationary Wilson response on the active marginal

A finite split of the logarithmic coordinates gives exact normalized
marginal and fiber laws. The conditional mean of the Haar correction
is the correction for the marginal cost with the retained tangent.
Every discarded coordinate contributes zero mean at each fixed
retained field.

For the selected current roots, the score is a function of the
unpinned roots in the first two history layers. The signed
curvature identity therefore charges the score-residual pairing
against that actual marginal. The lower bound retains both the
Haar contact and the positive regularization term of the stationary
solve. The one-sided bound on the pairing is an explicit hypothesis
of the resulting reserve criterion.

For each selected spike the finite-coupling inverse localizes the
stationary shift. The mean mixed Ward contact then has a summable
spatial row on the full pinned law, including its bad factors.

A change of one pinned root gives an exact likelihood tilt on the
common free Haar coordinates with range four. The cost modulus
controls the conditioning error by the pin chord times the bad
probabilities of the two actual regional laws.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

noncomputable section

open MeasureTheory Finset
open scoped Classical ContDiff Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarCompensation

open SU2WilsonCoordinates SU2WilsonAveragedRelativeEntropy
open WilsonCurrentStationaryResponse
open Mettapedia.ProbabilityTheory.LogConcave

section CoordinateMarginal

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev productLogHaar (X : Type*) [Fintype X] : Measure (X → Vector) :=
  Measure.pi (fun _ : X => logHaar)

/-- Fix the retained logarithmic coordinates and keep the original action on the complement. -/
def logFiberCost (T : Finset I) (H : (I → Vector) → ℝ) (a : T → Vector)
    (b : {i // i ∉ T} → Vector) : ℝ :=
  H (joinSelectedLinear T (a,b))

/-- Integrate the complementary coordinates with their full product Haar measure. -/
def logMarginalPartition (T : Finset I) (H : (I → Vector) → ℝ) (a : T → Vector) : ℝ :=
  ∫ b, Real.exp (-logFiberCost T H a b) ∂productLogHaar {i // i ∉ T}

/-- The generated cost, before multiplying by the retained Haar factors. -/
def logMarginalCost (T : Finset I) (H : (I → Vector) → ℝ) (a : T → Vector) : ℝ :=
  -Real.log (logMarginalPartition T H a)

private lemma integrable_productLogHaar {X : Type*} [Fintype X]
    (F : (X → Vector) → ℝ) (hF : Continuous F) : Integrable F (productLogHaar X) := by
  have he := Measure.restrict_eq_self_of_ae_mem (pi_logHaar_ae_closedBall (ι := X))
  change Integrable F (Measure.pi (fun _ : X => logHaar))
  rw [← he]
  exact hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma contDiff_logFiberCost (T : Finset I) (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (a : T → Vector) : ContDiff ℝ ω (logFiberCost T H a) :=
  hH.comp ((joinSelectedLinear T).contDiff.comp (contDiff_const.prodMk contDiff_id))

lemma logMarginalPartition_pos (T : Finset I) (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (a : T → Vector) : 0 < logMarginalPartition T H a := by
  unfold logMarginalPartition
  exact integral_exp_pos (integrable_productLogHaar _
    (Real.continuous_exp.comp (contDiff_logFiberCost T H hH a).continuous.neg))

private lemma logMarginalPartition_chart (T : Finset I) (H : (I → Vector) → ℝ) :
    logMarginalPartition T H =
      fun a => ∫ b in Metric.closedBall (0 : {i // i ∉ T} → Vector) Real.pi,
        Real.exp (-H (joinSelectedLinear T (a,b))) * productJacobian b := by
  funext a
  unfold logMarginalPartition
  rw [integral_pi_logHaar, integral_closedBall_mul_productJacobian]
  apply integral_congr_ae
  exact ae_of_all _ (fun b => mul_comm _ _)

lemma contDiff_logMarginalPartition (T : Finset I) (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H) :
    ContDiff ℝ 2 (logMarginalPartition T H) := by
  rw [logMarginalPartition_chart]
  refine contDiff_two_integral_compact
    (fun p : (T → Vector) × ({i // i ∉ T} → Vector) =>
      Real.exp (-H (joinSelectedLinear T p)) * productJacobian p.2) ?_
      (isCompact_closedBall (0 : {i // i ∉ T} → Vector) Real.pi)
  exact (((hH.comp (joinSelectedLinear T).contDiff).neg.exp).mul
    (contDiff_productJacobian.comp contDiff_snd)).of_le (by simp)

lemma contDiff_logMarginalCost (T : Finset I) (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H) :
    ContDiff ℝ 2 (logMarginalCost T H) :=
  ((contDiff_logMarginalPartition T H hH).log
    (fun a => (logMarginalPartition_pos T H hH a).ne')).neg

private lemma exp_neg_logMarginalCost (T : Finset I) (H : (I → Vector) → ℝ)
    (hH : ContDiff ℝ ω H) (a : T → Vector) :
    Real.exp (-logMarginalCost T H a) = logMarginalPartition T H a := by
  rw [logMarginalCost, neg_neg, Real.exp_log (logMarginalPartition_pos T H hH a)]

private lemma integral_law_ratio {X : Type*} [Fintype X] (K F : (X → Vector) → ℝ) :
    (∫ x, F x ∂law K) =
      (∫ x, Real.exp (-K x) * F x ∂productLogHaar X) /
      (∫ x, Real.exp (-K x) ∂productLogHaar X) := by
  unfold law
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]

/-- The derivative of the exact marginal cost is the conditional mean of the original score. -/
theorem fderiv_logMarginalCost (T : Finset I) (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (a u : T → Vector) :
    fderiv ℝ (logMarginalCost T H) a u =
      ∫ b, fderiv ℝ H (joinSelectedLinear T (a,b)) (joinSelectedLinear T (u,0))
        ∂law (logFiberCost T H a) := by
  let L := joinSelectedLinear T
  let J : ({i // i ∉ T} → Vector) → ℝ := productJacobian
  let K (p : (T → Vector) × ({i // i ∉ T} → Vector)) := H (L p)
  let F (p : (T → Vector) × ({i // i ∉ T} → Vector)) := Real.exp (-K p) * J p.2
  let Z := logMarginalPartition T H
  let V (b : {i // i ∉ T} → Vector) := fderiv ℝ H (L (a,b)) (L (u,0))
  have hK : ContDiff ℝ ω K := hH.comp L.contDiff
  have hJ : ContDiff ℝ ω J := contDiff_productJacobian
  have hF : ContDiff ℝ 1 F := (hK.neg.exp.mul (hJ.comp contDiff_snd)).of_le (by simp)
  have hZ := contDiff_logMarginalPartition T H hH
  have hpos := logMarginalPartition_pos T H hH a
  have hD (b : {i // i ∉ T} → Vector) :
      fderiv ℝ F (a,b) (u,0) = -(Real.exp (-K (a,b)) * V b * J b) := by
    have hK1 : ContDiff ℝ 1 K := hK.of_le (by simp)
    have hJ1 : ContDiff ℝ 1 (fun p : (T → Vector) × ({i // i ∉ T} → Vector) => J p.2) :=
      (hJ.comp contDiff_snd).of_le (by simp)
    change fderiv ℝ (fun p => Real.exp (-K p) * J p.2) (a,b) (u,0) = _
    rw [fderiv_mul_apply _ _ hK1.neg.exp hJ1]
    have hD2 : fderiv ℝ (fun p : (T → Vector) × ({i // i ∉ T} → Vector) => J p.2)
        (a,b) (u,0) = 0 := by
      let P := ContinuousLinearMap.snd ℝ (T → Vector) ({i // i ∉ T} → Vector)
      change fderiv ℝ (fun p => J (P p)) (a,b) (u,0) = 0
      rw [fderiv_comp_linear_apply J (hJ.of_le (by simp)) P (a,b) (u,0)]
      simp [P]
    have hDK : fderiv ℝ K (a,b) (u,0) = V b :=
      fderiv_comp_linear_apply _ (hH.of_le (by simp)) L _ _
    rw [hD2, fderiv_exp (f := fun p => -K p) (hK1.neg.differentiable (by norm_num) _),
      fderiv_fun_neg, smul_apply, neg_apply, smul_eq_mul, hDK]
    ring
  have hDZ : fderiv ℝ Z a u =
      -(∫ b, Real.exp (-logFiberCost T H a b) * V b ∂productLogHaar {i // i ∉ T}) := by
    rw [show Z = fun a => ∫ b in Metric.closedBall (0 : {i // i ∉ T} → Vector) Real.pi, F (a,b)
      from logMarginalPartition_chart T H]
    rw [fderiv_integral_compact_apply F hF _ _ (isCompact_closedBall _ _)]
    simp_rw [hD]
    rw [integral_neg, integral_pi_logHaar, integral_closedBall_mul_productJacobian]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun b => mul_comm _ _)
  change fderiv ℝ (fun a => -Real.log (Z a)) a u = ∫ b, V b ∂law (logFiberCost T H a)
  rw [fderiv_fun_neg, fderiv.log (hZ.differentiable (by norm_num) a) hpos.ne']
  simp only [neg_apply, smul_apply, smul_eq_mul]
  rw [hDZ, integral_law_ratio]
  change -((Z a)⁻¹ * - (∫ b, Real.exp (-logFiberCost T H a b) * V b
    ∂productLogHaar {i // i ∉ T})) =
      (∫ b, Real.exp (-logFiberCost T H a b) * V b ∂productLogHaar {i // i ∉ T}) / Z a
  ring


/-- Exact iterated integration under the tilted product law, with both normalizers explicit. -/
theorem integral_law_split (T : Finset I) (H F : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (hF : Integrable (fun B => Real.exp (-H B) * F B) (Measure.pi (fun _ : I => logHaar))) :
    (∫ B, F B ∂law H) =
      ∫ a, (∫ b, F (joinSelectedLinear T (a,b)) ∂law (logFiberCost T H a))
        ∂law (logMarginalCost T H) := by
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => Vector) (fun i => i ∈ T)
  let L := joinSelectedLinear T
  let μ := productLogHaar I
  let ρ := productLogHaar T
  let τ := productLogHaar {i // i ∉ T}
  let Z := ∫ B, Real.exp (-H B) ∂μ
  have hE : MeasurePreserving E.symm (ρ.prod τ) μ := by
    have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : I => logHaar)
      (fun i => i ∈ T)).symm E
    rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ T)) (inferInstance : Fintype T)] at h
    exact h
  have hD : Integrable (fun B => Real.exp (-H B)) μ :=
    integrable_productLogHaar _ (Real.continuous_exp.comp hH.continuous.neg)
  have hD' := hE.integrable_comp_of_integrable hD
  have hF' := hE.integrable_comp_of_integrable hF
  change Integrable (fun p => Real.exp (-H (L p))) (ρ.prod τ) at hD'
  change Integrable (fun p => Real.exp (-H (L p)) * F (L p)) (ρ.prod τ) at hF'
  have hZ : (∫ a, Real.exp (-logMarginalCost T H a) ∂ρ) = Z := by
    simp_rw [exp_neg_logMarginalCost T H hH]
    change (∫ a, (∫ b, Real.exp (-H (L (a,b))) ∂τ) ∂ρ) = Z
    rw [← integral_prod _ hD']
    exact hE.integral_comp' (fun B => Real.exp (-H B))
  have hRow (a : T → Vector) :
      Real.exp (-logMarginalCost T H a) * (∫ b, F (L (a,b)) ∂law (logFiberCost T H a)) =
      ∫ b, Real.exp (-H (L (a,b))) * F (L (a,b)) ∂τ := by
    rw [exp_neg_logMarginalCost T H hH, integral_law_ratio]
    change logMarginalPartition T H a * (_ / logMarginalPartition T H a) = _
    exact mul_div_cancel₀ _ (logMarginalPartition_pos T H hH a).ne'
  rw [integral_law_ratio H F, integral_law_ratio (logMarginalCost T H)]
  change (∫ B, Real.exp (-H B) * F B ∂μ) / Z =
    (∫ a, Real.exp (-logMarginalCost T H a) *
      (∫ b, F (L (a,b)) ∂law (logFiberCost T H a)) ∂ρ) /
    (∫ a, Real.exp (-logMarginalCost T H a) ∂ρ)
  simp_rw [hZ, hRow]
  rw [← integral_prod _ hF']
  exact congrArg (fun x : ℝ => x / Z) (hE.integral_comp'
    (fun B => Real.exp (-H B) * F B)).symm

/-- The retained coordinate projection pushes the full law to the actual generated law. -/
theorem map_law_restrict (T : Finset I) (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H) :
    (law H).map (fun B (i : T) => B i.val) = law (logMarginalCost T H) := by
  let P (B : I → Vector) (i : T) := B i.val
  have hP : Continuous P := continuous_pi (fun i => continuous_apply i.val)
  let _ : IsProbabilityMeasure (law H) := law_probability H hH.continuous
  let _ : IsProbabilityMeasure (law (logMarginalCost T H)) :=
    law_probability _ (contDiff_logMarginalCost T H hH).continuous
  let _ : IsProbabilityMeasure ((law H).map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.measurable.aemeasurable).mpr inferInstance
  let μ : FiniteMeasure (T → Vector) := ⟨(law H).map P, inferInstance⟩
  let ν : FiniteMeasure (T → Vector) := ⟨law (logMarginalCost T H), inferInstance⟩
  suffices h : μ = ν from congrArg (fun p : FiniteMeasure (T → Vector) => p.val) h
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro F
  change (∫ a, F a ∂(law H).map P) = ∫ a, F a ∂law (logMarginalCost T H)
  rw [integral_map hP.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  have hI := integrable_productLogHaar (fun B => Real.exp (-H B) * F (P B))
    ((Real.continuous_exp.comp hH.continuous.neg).mul (F.continuous.comp hP))
  rw [integral_law_split T H _ hH hI]
  apply integral_congr_ae
  filter_upwards [] with a
  have hPa (b : {i // i ∉ T} → Vector) : P (joinSelectedLinear T (a,b)) = a := by
    funext i
    change (if h : i.val ∈ T then a ⟨i.val,h⟩ else b ⟨i.val,h⟩) = a i
    rw [dite_eq_left i.property]
  simp_rw [hPa]
  let _ : IsProbabilityMeasure (law (logFiberCost T H a)) :=
    law_probability _ (contDiff_logFiberCost T H hH a).continuous
  simp


omit [Fintype I] in
private lemma join_retained (T : Finset I) (a : T → Vector)
    (b : {i // i ∉ T} → Vector) (i : T) :
    joinSelectedLinear T (a,b) i.val = a i := by
  change (if h : i.val ∈ T then a ⟨i.val,h⟩ else b ⟨i.val,h⟩) = a i
  rw [dite_eq_left i.property]

omit [Fintype I] in
private lemma join_complement (T : Finset I) (a : T → Vector)
    (b : {i // i ∉ T} → Vector) (i : {i // i ∉ T}) :
    joinSelectedLinear T (a,b) i.val = b i := by
  change (if h : i.val ∈ T then a ⟨i.val,h⟩ else b ⟨i.val,h⟩) = b i
  rw [dite_eq_right i.property]

omit [Fintype I] in
private lemma join_retained_single (T : Finset I) (i : T) (u : Vector) :
    joinSelectedLinear T (Pi.single i u, 0) = Pi.single i.val u := by
  funext k
  by_cases hk : k ∈ T
  · rw [join_retained T _ _ ⟨k,hk⟩]
    simp [Pi.single_apply, Subtype.ext_iff]
  · have he : k ≠ i.val := fun h => hk (h.symm ▸ i.property)
    rw [join_complement T _ _ ⟨k,hk⟩, Pi.single_eq_of_ne he, Pi.zero_apply]

omit [Fintype I] in
private lemma join_complement_single (T : Finset I) (i : {i // i ∉ T}) (u : Vector) :
    joinSelectedLinear T (0, Pi.single i u) = Pi.single i.val u := by
  funext k
  by_cases hk : k ∈ T
  · have he : k ≠ i.val := fun h => i.property (h ▸ hk)
    rw [join_retained T _ _ ⟨k,hk⟩, Pi.single_eq_of_ne he, Pi.zero_apply]
  · rw [join_complement T _ _ ⟨k,hk⟩]
    simp [Pi.single_apply, Subtype.ext_iff]

private lemma fderiv_join_retained (T : Finset I) (H : (I → Vector) → ℝ)
    (hH : ContDiff ℝ 1 H) (a : T → Vector) (b : {i // i ∉ T} → Vector) (u : T → Vector) :
    fderiv ℝ (fun a => H (joinSelectedLinear T (a,b))) a u =
      fderiv ℝ H (joinSelectedLinear T (a,b)) (joinSelectedLinear T (u,0)) := by
  let L := joinSelectedLinear T
  have hj := L.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b)
  have hd := ((hH.differentiable (by norm_num) (L (a,b))).hasFDerivAt.comp a hj).fderiv
  exact congrArg (fun f : (T → Vector) →L[ℝ] ℝ => f u) hd

private lemma fderiv_join_complement (T : Finset I) (H : (I → Vector) → ℝ)
    (hH : ContDiff ℝ 1 H) (a : T → Vector) (b : {i // i ∉ T} → Vector)
    (u : {i // i ∉ T} → Vector) :
    fderiv ℝ (logFiberCost T H a) b u =
      fderiv ℝ H (joinSelectedLinear T (a,b)) (joinSelectedLinear T (0,u)) := by
  let L := joinSelectedLinear T
  have hj := L.hasFDerivAt.comp b (hasFDerivAt_prodMk_right (𝕜 := ℝ) a b)
  have hd := ((hH.differentiable (by norm_num) (L (a,b))).hasFDerivAt.comp b hj).fderiv
  exact congrArg (fun f : ({i // i ∉ T} → Vector) →L[ℝ] ℝ => f u) hd

omit [Fintype I] in
private lemma scoreCorrection_const (H : (I → Vector) → ℝ) (i : I) (u : Vector)
    (B : I → Vector) :
    scoreCorrection H (fun _ => 1) i u B =
      amplitude i B * fderiv ℝ H B (Pi.single i u) -
        2 * fderiv ℝ (amplitude i) B (Pi.single i u) := by
  simp [scoreCorrection]

/-- A correction in a discarded coordinate is exactly the correction of that conditional fiber. -/
lemma scoreCorrection_complement (T : Finset I) (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (a : T → Vector) (b : {i // i ∉ T} → Vector) (i : {i // i ∉ T}) (u : Vector) :
    scoreCorrection H (fun _ => 1) i.val u (joinSelectedLinear T (a,b)) =
      scoreCorrection (logFiberCost T H a) (fun _ => 1) i u b := by
  have hA : logFiberCost T (amplitude i.val) a = amplitude i := by
    funext b
    simp [logFiberCost, amplitude, join_complement T a b i]
  have hD := fderiv_join_complement T (amplitude i.val) ((contDiff_amplitude i.val).of_le (by simp))
    a b (Pi.single i u)
  rw [hA, join_complement_single] at hD
  rw [scoreCorrection_const, scoreCorrection_const,
    fderiv_join_complement T H (hH.of_le (by simp)), join_complement_single, hD]
  change amplitude i.val (joinSelectedLinear T (a,b)) * _ - _ = _
  simp only [← hA, logFiberCost]

/-- Every discarded-coordinate correction averages to zero at each fixed retained field. -/
theorem integral_scoreCorrection_complement (T : Finset I) (H : (I → Vector) → ℝ)
    (hH : ContDiff ℝ ω H) (a : T → Vector) (i : {i // i ∉ T}) (u : Vector) :
    (∫ b, scoreCorrection H (fun _ => 1) i.val u (joinSelectedLinear T (a,b))
        ∂law (logFiberCost T H a)) = 0 := by
  simp_rw [scoreCorrection_complement T H hH]
  exact scoreCorrection_mean_zero _ _ ((contDiff_logFiberCost T H hH a).of_le (by simp))
    contDiff_const i u

/-- The retained coordinate correction differentiates the actual marginal cost. -/
lemma integral_scoreCorrection_retained (T : Finset I) (H : (I → Vector) → ℝ)
    (hH : ContDiff ℝ ω H) (a : T → Vector) (i : T) (u : Vector) :
    (∫ b, scoreCorrection H (fun _ => 1) i.val u (joinSelectedLinear T (a,b))
        ∂law (logFiberCost T H a)) =
      scoreCorrection (logMarginalCost T H) (fun _ => 1) i u a := by
  let μ := law (logFiberCost T H a)
  let V (b : {i // i ∉ T} → Vector) :=
    fderiv ℝ H (joinSelectedLinear T (a,b)) (Pi.single i.val u)
  have hV : Continuous V :=
    ((hH.continuous_fderiv (by simp)).comp
      ((joinSelectedLinear T).continuous.comp (continuous_const.prodMk continuous_id))).clm_apply
        continuous_const
  let _ : IsProbabilityMeasure μ := law_probability _
    (contDiff_logFiberCost T H hH a).continuous
  have hVi := WilsonHaarCorrectionMoments.integrable_continuous (logFiberCost T H a) V hV
  have hW := fderiv_logMarginalCost T H hH a (Pi.single i u)
  rw [join_retained_single] at hW
  change fderiv ℝ (logMarginalCost T H) a (Pi.single i u) = ∫ b, V b ∂μ at hW
  have hA (b : {i // i ∉ T} → Vector) : (fun x => amplitude i.val (joinSelectedLinear T (x,b))) =
      amplitude i := by
    funext a
    simp [amplitude, join_retained T a b i]
  have hAderiv (b : {i // i ∉ T} → Vector) :=
    fderiv_join_retained T (amplitude i.val) ((contDiff_amplitude i.val).of_le (by simp))
      a b (Pi.single i u)
  have hDA (b : {i // i ∉ T} → Vector) :
      fderiv ℝ (amplitude i.val) (joinSelectedLinear T (a,b)) (Pi.single i.val u) =
      fderiv ℝ (amplitude i) a (Pi.single i u) := by
    have hh := hAderiv b
    rw [hA b, join_retained_single] at hh
    exact hh.symm
  simp_rw [scoreCorrection_const, hDA]
  have hAE (b : {i // i ∉ T} → Vector) :
      amplitude i.val (joinSelectedLinear T (a,b)) = amplitude i a :=
    congrFun (hA b) a
  simp_rw [hAE]
  change (∫ b, amplitude i a * V b - 2 * fderiv ℝ (amplitude i) a (Pi.single i u) ∂μ) = _
  rw [integral_sub (hVi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, hW]
  rfl

/-- Conditional integration sends the product-Haar correction to the correction
of the generated marginal, with the complementary terms removed by integration by parts. -/
theorem integral_constantCorrection_fiber (T : Finset I) (H : (I → Vector) → ℝ)
    (hH : ContDiff ℝ ω H) (m : I → Vector) (a : T → Vector) :
    (∫ b, constantCorrection H m (joinSelectedLinear T (a,b))
        ∂law (logFiberCost T H a)) =
      constantCorrection (logMarginalCost T H) (fun i => m i.val) a := by
  let ν := law (logFiberCost T H a)
  have hI (i : I) : Integrable (fun b => scoreCorrection H (fun _ => 1) i (m i)
        (joinSelectedLinear T (a,b))) ν :=
    WilsonHaarCorrectionMoments.integrable_continuous _ _
      ((contDiff_scoreCorrection_all H _ hH contDiff_const i (m i)).continuous.comp
        ((joinSelectedLinear T).continuous.comp (continuous_const.prodMk continuous_id)))
  have hsplit (b : {i // i ∉ T} → Vector) :
      constantCorrection H m (joinSelectedLinear T (a,b)) =
        (∑ i : T, scoreCorrection H (fun _ => 1) i.val (m i.val) (joinSelectedLinear T (a,b))) +
        ∑ i : {i // i ∉ T}, scoreCorrection H (fun _ => 1) i.val (m i.val) (joinSelectedLinear T (a,b)) :=
    by
      unfold constantCorrection
      have hh := (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ T)
        (fun i => scoreCorrection H (fun _ => 1) i (m i) (joinSelectedLinear T (a,b)))).symm
      convert! hh using 1; congr!
  simp_rw [hsplit]
  change (∫ b, _ ∂ν) = _
  have hRet := integrable_finsetSum (Finset.univ : Finset T) (fun i _ => hI i.val)
  have hDrop := integrable_finsetSum (Finset.univ : Finset {i // i ∉ T}) (fun i _ => hI i.val)
  rw [integral_add hRet hDrop, integral_finsetSum _ (fun i _ => hI i.val),
    integral_finsetSum _ (fun i _ => hI i.val)]
  dsimp only [ν]
  simp only [integral_scoreCorrection_complement T H hH, integral_scoreCorrection_retained T H hH,
    Finset.sum_const_zero, add_zero, constantCorrection]


/-- The sigma algebra generated by the retained log coordinates. -/
@[instance_reducible]
def retainedLogSigma (T : Finset I) : MeasurableSpace (I → Vector) :=
  MeasurableSpace.comap (fun B (i : T) => B i.val) inferInstance

omit [DecidableEq I] in
lemma retainedLogSigma_le (T : Finset I) :
    retainedLogSigma T ≤ (inferInstance : MeasurableSpace (I → Vector)) :=
  measurable_iff_comap_le.mp ((continuous_pi (fun i : T => continuous_apply i.val)).measurable)

omit [DecidableEq I] in
private lemma integrable_weighted_indicator (H F : (I → Vector) → ℝ)
    (hH : Continuous H) (hF : Continuous F) {s : Set (I → Vector)} (hs : MeasurableSet s) :
    Integrable (fun B => Real.exp (-H B) * s.indicator F B) (productLogHaar I) := by
  have h := (integrable_productLogHaar (fun B => Real.exp (-H B) * F B)
    ((Real.continuous_exp.comp hH.neg).mul hF)).indicator hs
  refine h.congr (ae_of_all _ (fun B => ?_))
  by_cases hB : B ∈ s <;> simp [hB]

/-- A continuous fiber mean is a version of the normalized conditional expectation. -/
theorem ae_eq_condExp_fiber_mean (T : Finset I) (H F : (I → Vector) → ℝ)
    (M : (T → Vector) → ℝ) (hH : ContDiff ℝ ω H) (hF : Continuous F) (hM : Continuous M)
    (hFiber : ∀ a, (∫ b, F (joinSelectedLinear T (a,b)) ∂law (logFiberCost T H a)) = M a) :
    let μ := law H
    (fun B => M (fun i : T => B i.val)) =ᵐ[μ] μ[F | retainedLogSigma T] := by
  dsimp only
  let P (B : I → Vector) (i : T) := B i.val
  let μ := law H
  have hP : Continuous P := continuous_pi (fun i => continuous_apply i.val)
  let _ : IsProbabilityMeasure μ := law_probability H hH.continuous
  have hmk := retainedLogSigma_le T
  have hMP := WilsonHaarCorrectionMoments.integrable_continuous H (M ∘ P) (hM.comp hP)
  have hFi := WilsonHaarCorrectionMoments.integrable_continuous H F hF
  have hPm : @Measurable _ _ (retainedLogSigma T) inferInstance P :=
    measurable_iff_comap_le.mpr le_rfl
  change M ∘ P =ᵐ[μ] μ[F | retainedLogSigma T]
  refine ae_eq_condExp_of_forall_setIntegral_eq hmk hFi (fun s _ _ => hMP.integrableOn) ?_
    (hM.measurable.comp hPm).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  have hs0 := hmk _ hs
  obtain ⟨t, ht, htEq⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hem (a : T → Vector) (b : {i // i ∉ T} → Vector) :
      P (joinSelectedLinear T (a,b)) = a := funext (join_retained T a b)
  have hleft := integral_law_split T H (s.indicator (M ∘ P)) hH
    (integrable_weighted_indicator H (M ∘ P) hH.continuous (hM.comp hP) hs0)
  have hright := integral_law_split T H (s.indicator F) hH
    (integrable_weighted_indicator H F hH.continuous hF hs0)
  rw [← integral_indicator hs0, ← integral_indicator hs0]
  change (∫ B, s.indicator (M ∘ P) B ∂law H) = ∫ B, s.indicator F B ∂law H
  rw [hleft, hright]
  apply integral_congr_ae
  filter_upwards [] with a
  have hm (b : {i // i ∉ T} → Vector) :
      joinSelectedLinear T (a,b) ∈ s ↔ a ∈ t := by
    rw [← htEq]
    change P (joinSelectedLinear T (a,b)) ∈ t ↔ a ∈ t
    rw [hem]
  let _ : IsProbabilityMeasure (law (logFiberCost T H a)) :=
    law_probability _ (contDiff_logFiberCost T H hH a).continuous
  by_cases ha : a ∈ t
  · have hma (b : {i // i ∉ T} → Vector) := (hm b).mpr ha
    simp_rw [Set.indicator_of_mem (hma _), Function.comp_apply, hem]
    simpa only [integral_const, probReal_univ, one_smul] using (hFiber a).symm
  · have hma (b : {i // i ∉ T} → Vector) : joinSelectedLinear T (a,b) ∉ s :=
      fun hb => ha ((hm b).mp hb)
    simp_rw [Set.indicator_of_notMem (hma _)]

end CoordinateMarginal
end Mettapedia.QuantumTheory.YangMills.WilsonHaarCompensation

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentMarginalResponse

open SU2WilsonCoordinates SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedRelativeEntropy WilsonCurrentScoreEnergy WilsonCurrentScoreNormalForm
open WilsonCurrentScoreForcing
open WilsonCurrentStationaryResponse WilsonCurrentWard WilsonHaarCompensation
open WilsonHaarCorrectionMoments (integrable_continuous amplitudeField)
open WilsonBoundaryScoreForcing (coarsestL currentRate currentRate_pos)

/-- The unpinned coordinates in the first two available history layers. -/
def activeFreeCoordinates (n j : ℕ) (S : Finset (NoiseIndex n j)) : Finset (Complement n j S) :=
  univ.filter (fun i => ∀ B, activeProjection n j B i.val = B i.val)

private lemma activeProjection_split (n j : ℕ) (S : Finset (NoiseIndex n j))
    (a : activeFreeCoordinates n j S → Vector)
    (b : {i // i ∉ activeFreeCoordinates n j S} → Vector) :
    let L := joinSelectedLinear (activeFreeCoordinates n j S)
    activeProjection n j (complementL S (L (a,b))) =
      activeProjection n j (complementL S (L (a,0))) := by
  dsimp only
  let T := activeFreeCoordinates n j S
  let L := joinSelectedLinear T
  funext i
  rcases activeProjection_coordinate n j i with h | h
  · rw [h, h, complementL_apply, complementL_apply]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
      let k : Complement n j S := ⟨i,hi⟩
      have hk : k ∈ T := mem_filter.mpr ⟨mem_univ _, h⟩
      exact (join_retained T a b ⟨k,hk⟩).trans (join_retained T a 0 ⟨k,hk⟩).symm
  · rw [h, h]

/-- The pinned Wilson cost after exactly integrating the finer complementary layers. -/
def activeMarginalCost (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :
    (activeFreeCoordinates n j S → Vector) → ℝ :=
  logMarginalCost (activeFreeCoordinates n j S) (fiberRawCost n j β α S)

/-- The selected current score as a function of the active free coordinates. -/
def activeScore (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (A : S → Vector)
    (a : activeFreeCoordinates n j S → Vector) : ℝ :=
  compensatedScore n j β α S A 0 (joinSelectedLinear (activeFreeCoordinates n j S) (a,0))

lemma score_eq_activeScore (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hS : IsCurrent S) (A : S → Vector) (a : activeFreeCoordinates n j S → Vector)
    (b : {i // i ∉ activeFreeCoordinates n j S} → Vector) :
    compensatedScore n j β α S A 0 (joinSelectedLinear (activeFreeCoordinates n j S) (a,b)) =
      activeScore n j β α S A a := by
  let C := coordinateScore n j β α 1 (coarsestL n j (joinSelectedLinear S (A,0)))
  unfold activeScore
  rw [selected_score_eq_coordinate n j β α S hS A, selected_score_eq_coordinate n j β α S hS A]
  change C (complementL S _) = C (complementL S _)
  exact (coordinateScore_active n j β α 1 _ _).trans
    ((congrArg C (activeProjection_split n j S a b)).trans
      (coordinateScore_active n j β α 1 _ _).symm)

/-- The residual after exact conditional averaging over the older fields. -/
def activeResidual (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (A : S → Vector)
    (m : Complement n j S → Vector) (a : activeFreeCoordinates n j S → Vector) : ℝ :=
  activeScore n j β α S A a +
    constantCorrection (activeMarginalCost n j β α S) (fun i => m i.val) a

lemma continuous_activeScore (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (A : S → Vector) :
    Continuous (activeScore n j β α S A) :=
  (contDiff_compensatedScore_all n j β α S A 0).continuous.comp
    ((joinSelectedLinear (activeFreeCoordinates n j S)).continuous.comp
      (continuous_id.prodMk continuous_const))

lemma continuous_activeResidual (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S → Vector) (m : Complement n j S → Vector) :
    Continuous (activeResidual n j β α S A m) := by
  have h := contDiff_logMarginalCost (activeFreeCoordinates n j S) (fiberRawCost n j β α S)
    (contDiff_fiberRawCost n j β α S)
  apply (continuous_activeScore n j β α S A).add
  unfold constantCorrection
  exact continuous_finsetSum _ (fun i _ => (contDiff_scoreCorrection _ _ h
    contDiff_const i (m i.val)).continuous)

theorem map_active_law (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :
    (freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0).map
      (fun B (i : activeFreeCoordinates n j S) => B i.val) =
    law (activeMarginalCost n j β α S) := by
  rw [← law_fiberRawCost]
  exact map_law_restrict _ _ (contDiff_fiberRawCost n j β α S)

lemma integral_residual_fiber (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hS : IsCurrent S) (A : S → Vector) (m : Complement n j S → Vector)
    (a : activeFreeCoordinates n j S → Vector) :
    let T := activeFreeCoordinates n j S
    let H := fiberRawCost n j β α S
    let f := compensatedScore n j β α S A 0
    (∫ b, (f + constantCorrection H m) (joinSelectedLinear T (a,b))
      ∂law (logFiberCost T H a)) = activeResidual n j β α S A m a := by
  dsimp only
  let T := activeFreeCoordinates n j S
  let H := fiberRawCost n j β α S
  let K := logFiberCost T H a
  have hH := contDiff_fiberRawCost n j β α S
  let _ : IsProbabilityMeasure (law K) :=
    law_probability K (contDiff_logFiberCost T H hH a).continuous
  simp only [Pi.add_apply]
  simp_rw [score_eq_activeScore n j β α S hS A]
  change (∫ b, activeScore n j β α S A a + constantCorrection H m (joinSelectedLinear T (a,b))
    ∂law K) = activeResidual n j β α S A m a
  have hR : Integrable (fun b => constantCorrection H m (joinSelectedLinear T (a,b))) (law K) :=
    integrable_continuous K _
      ((contDiff_constantCorrection H hH m).continuous.comp
        ((joinSelectedLinear T).continuous.comp (continuous_const.prodMk continuous_id)))
  rw [integral_add (integrable_const _) hR, integral_const]
  simp only [probReal_univ, one_smul]
  dsimp only [K]
  rw [integral_constantCorrection_fiber T H hH m a]
  rfl

/-- The conditional expectation of the residual uses the active generated cost
and the restricted shift, with every older-coordinate correction integrated out. -/
theorem activeResidual_ae_eq_condExp (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hS : IsCurrent S) (A : S → Vector) (m : Complement n j S → Vector) :
    let ν := freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0
    let R := compensatedScore n j β α S A 0 + constantCorrection (fiberRawCost n j β α S) m
    (fun B => activeResidual n j β α S A m (fun i => B i.val)) =ᵐ[ν]
      ν[R | retainedLogSigma (activeFreeCoordinates n j S)] := by
  dsimp only
  rw [← law_fiberRawCost]
  have hH := contDiff_fiberRawCost n j β α S
  exact ae_eq_condExp_fiber_mean _ _ _ _ hH
    ((contDiff_compensatedScore_all n j β α S A 0).continuous.add
      (contDiff_constantCorrection _ hH m).continuous)
    (continuous_activeResidual n j β α S A m) (integral_residual_fiber n j β α S hS A m)


/-- The signed pairing on the full pinned law equals its pairing on the exact active marginal. -/
theorem active_score_residual_pair (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hS : IsCurrent S) (A : S → Vector) (m : Complement n j S → Vector) :
    let ν := freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0
    let H := fiberRawCost n j β α S
    let f := compensatedScore n j β α S A 0
    (∫ B, f B * (f + constantCorrection H m) B ∂ν) =
      ∫ a, activeScore n j β α S A a * activeResidual n j β α S A m a
        ∂law (activeMarginalCost n j β α S) := by
  dsimp only
  rw [← law_fiberRawCost]
  let T := activeFreeCoordinates n j S
  let L := joinSelectedLinear T
  let H := fiberRawCost n j β α S
  let f := compensatedScore n j β α S A 0
  let R := f + constantCorrection H m
  have hH := contDiff_fiberRawCost n j β α S
  have hf := (contDiff_compensatedScore_all n j β α S A 0).continuous
  have hR : Continuous R := hf.add (contDiff_constantCorrection H hH m).continuous
  have hI := integrable_productLogHaar (fun B => Real.exp (-H B) * (f B * R B))
    ((Real.continuous_exp.comp hH.continuous.neg).mul (hf.mul hR))
  change (∫ B, f B * R B ∂law H) = ∫ a, _ ∂law (logMarginalCost T H)
  rw [integral_law_split T H _ hH hI]
  apply integral_congr_ae
  filter_upwards [] with a
  change (∫ b, f (L (a,b)) * R (L (a,b)) ∂law (logFiberCost T H a)) = _
  have hfib (b : {i // i ∉ T} → Vector) : f (L (a,b)) = activeScore n j β α S A a :=
    score_eq_activeScore n j β α S hS A a b
  simp_rw [hfib]
  rw [integral_const_mul]
  exact congrArg (fun x : ℝ => activeScore n j β α S A a * x)
    (integral_residual_fiber n j β α S hS A m a)

open SU2WilsonAveragedEntropy (normalizerThreshold)
open SU2WilsonAveragedSmallFieldHessian (fixedChartCost)
open WilsonBadCorrectionEnvelope
open WilsonCurrentScoreRemainder (factorFourthBudget factorFourthBudget_pos)
open WilsonHistoryCollarConcentration (logSourceRate_pos)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass)
open Mettapedia.Analysis.DirectionalTaylor (hessianProbe)

/-- The signed reserve charges only the actual active score-residual pairing. -/
theorem active_signed_reserve_lower {α β : ℝ}
    (hα : 4 ≤ α) (hα8 : α ≤ 8) (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β)
    (hβ : 1 ≤ β) (n : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S → Vector) (m : Complement n j S → Vector) (hm : Stationary n j β α S A m) :
    (β * currentRate + 2/3 - (2 + 134 * factorFourthBudget * twoLayerBudget) *
      meanContactBound α j) * mass A + (4/3) * mass m -
      (∫ a, activeScore n j β α S A a * activeResidual n j β α S A m a
        ∂law (activeMarginalCost n j β α S)) ≤
      deriv (deriv (fun t : ℝ => selectedCoordinateCost n j β α S (t • A))) 0 := by
  let H := fiberRawCost n j β α S
  let ν := freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0
  let f := compensatedScore n j β α S A 0
  let W := constantCorrection H m
  let C := meanContactBound α j
  let M := 134 * factorFourthBudget * twoLayerBudget
  let Y := joinSelectedLinear S (A,0)
  let X := mass (activeProjection n j (complementL S m))
  have hlaw : law H = ν := law_fiberRawCost n j β α S
  have hH := contDiff_fiberRawCost n j β α S
  have hf : ContDiff ℝ 1 f := (contDiff_compensatedScore_all n j β α S A 0).of_le (by simp)
  have hW := (contDiff_constantCorrection H hH m).continuous
  have hfi : Integrable (fun B => f B ^ 2) (law H) :=
    integrable_continuous H _ (hf.continuous.pow 2)
  have hWint := integrable_continuous H (f * W) (hf.continuous.mul hW)
  have hsplit : (∫ B, f B * (f + W) B ∂law H) =
      (∫ B, f B ^ 2 ∂law H) + ∫ B, f B * W B ∂law H := by
    have hh : (fun B => f B * (f + W) B) = fun B => f B ^ 2 + f B * W B := by
      funext B
      simp only [Pi.add_apply]
      ring
    rw [hh]
    simpa only [Pi.mul_apply] using integral_add hfi hWint
  have hWpair : (∫ B, f B * W B ∂law H) =
      ∫ B, fderiv ℝ f B (amplitudeField B m) ∂law H :=
    constantCorrection_pair H f hH hf m
  have hPair := (active_score_residual_pair n j β α S hS A m).symm
  change (∫ a, _ ∂law (activeMarginalCost n j β α S)) = ∫ B, f B * (f + W) B ∂ν at hPair
  rw [← hlaw, hsplit, hWpair, hlaw] at hPair
  have ha : 0 < α := by linarith
  have hb : 0 ≤ β := by linarith
  have hc : 0 ≤ C := by
    unfold C meanContactBound
    positivity [factorFourthBudget_pos, logSourceRate_pos ha j, badFactorBudget_pos]
  have hA0 : 0 ≤ mass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcM : meanContactError α j β ≤ C := meanContactError_le ha j hb
  have hd0 := mean_hessianProbe_zero_fiber ha hα8 j hβd hβ n S Y
  rw [show Y = joinSelectedLinear S (A,0) from rfl, selectedDirection_mass] at hd0
  have hd := neg_le_of_abs_le (hd0.trans (mul_le_mul_of_nonneg_right hcM hA0))
  have ht0 := mean_current_mixed_contact_error ha hα8 j hβd hβ n S hS A m
  have ht := neg_le_of_abs_le (ht0.trans (mul_le_mul_of_nonneg_right hcM (add_nonneg hA0 hX0)))
  have hm0 : X ≤ M * mass A := stationary_shift_active_mass_le hα hα8 hβ n j S A m hm
  have hm1 := mul_le_mul_of_nonneg_left hm0 hc
  have hs := origin_stationary_contact_lower hα hb n j S hS A m hm
  rw [selectedCoordinateCost_signed_second n j β α S A 0]
  simp_rw [compensatedContact_zeroShift]
  change (β * currentRate + 2/3 - (2+M)*C)*mass A + (4/3)*mass m -
    (∫ a, _ ∂law (activeMarginalCost n j β α S)) ≤
    (∫ B, hessianProbe (fixedChartCost n j β α 1) Y Y (complementL S B) ∂ν) -
      (∫ B, f B ^ 2 ∂ν) + (2/3)*mass A
  dsimp only [ν, f, H, W, M, C, Y, X] at hPair hd ht hm1 hs ⊢
  unfold mass at hd ht hm1 hs ⊢
  linarith only [hPair, hd, ht, hm1, hs]

/-- A one-sided estimate of the active pairing pays the full selected curvature reserve at identity. -/
theorem active_reserve_of_signed_pair {α β : ℝ}
    (hα : 4 ≤ α) (hα8 : α ≤ 8) (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β)
    (hβ : 1 ≤ β) (hβc : stationaryContactThreshold α j ≤ β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S → Vector) (m : Complement n j S → Vector) (hm : Stationary n j β α S A m)
    (hR : (∫ a, activeScore n j β α S A a * activeResidual n j β α S A m a
        ∂law (activeMarginalCost n j β α S)) ≤ β * currentRate * mass A / 2) :
    ((3/8) * β * currentRate + 2/3) * mass A + (4/3) * mass m ≤
      deriv (deriv (fun t : ℝ => selectedCoordinateCost n j β α S (t • A))) 0 := by
  have h := active_signed_reserve_lower hα hα8 j hβd hβ n S hS A m hm
  have hc : (2 + 134 * factorFourthBudget * twoLayerBudget) * meanContactBound α j
      ≤ β * currentRate / 8 := by
    have hp := (div_le_iff₀ currentRate_pos).mp hβc
    change 8 * (2 + 134 * factorFourthBudget * twoLayerBudget) * meanContactBound α j
        ≤ β * currentRate at hp
    linarith only [hp]
  have hmA : 0 ≤ mass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcA := mul_le_mul_of_nonneg_right hc hmA
  linarith only [h, hR, hcA]

section StationaryLocality

open WilsonCurrentCorrectionLocality
open WilsonCurrentScoreRemainder (factorFourthBudget factorFourthBudget_pos)
open WilsonCurrentHessianRemainder (factor_second_mixed)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open WilsonCurrentScoreForcing (mask mask_apply)
open SU2WilsonAveragedRegional (FactorIndex factorSupport card_factorSupport_le factor_incidence_le)
open SU2WilsonAveragedResolvent (origin)
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments (realEmbed)
open Mettapedia.Analysis.DirectionalTaylor (hessianProbe)
open Matrix
open scoped ComplexOrder InnerProductSpace

/-- The normalized linear forcing in a single colour of the stationary solve. -/
def stationaryForcing (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S → Vector) (k : Fin 3) (p : Complement n j S) : ℝ :=
  -fderiv ℝ (compensatedScore n j β α S A 0) 0 (axisField k (Pi.single p 1)) / β

lemma stationary_eq_inverse {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector)
    (m : Complement n j S → Vector) (hm : Stationary n j β α S A m) (k : Fin 3) :
    realEmbed (fun i => m i k) =
      (precision n j β α S k)⁻¹ *ᵥ realEmbed (stationaryForcing n j β α S A k) := by
  let H := fiberRawCost n j β α S
  let PiK := precision n j β α S k
  have hcomp (c : Complement n j S → ℝ) :
      regularizedForm H m (axisField k c) =
      regularizedForm H (axisField k (fun i => m i k)) (axisField k c) := by
    calc
      _ = regularizedForm H (∑ l : Fin 3, axisField l (fun i => m i l)) (axisField k c) := by
        rw [axisField_sum]
      _ = _ := by
        rw [map_sum, _root_.sum_apply]
        apply sum_eq_single k
        · intro l _ hl
          exact regularizedForm_orthogonal_axes H ((contDiff_fiberRawCost n j β α S).of_le (by simp))
            (fiberRawCost_halfTurn n j β α S) l k hl _ _
        · exact fun h => (h (mem_univ k)).elim
  have hP : PiK *ᵥ realEmbed (fun i => m i k) =
      realEmbed (stationaryForcing n j β α S A k) := by
    rw [show PiK = precision n j β α S k from rfl, precision_mulVec]
    funext i
    have he := hm (axisField k (Pi.single i 1))
    simp only [realEmbed, ← hcomp, stationaryForcing, H, he]
  change _ = PiK⁻¹ *ᵥ _
  rw [← hP, mulVec_mulVec, nonsing_inv_mul PiK ((isUnit_iff_isUnit_det PiK).mp
    (precision_posDef hα hα8 hβ n j S k).isUnit), one_mulVec]

private lemma mask_spike (n j : ℕ) (D : Finset (NoiseIndex n j))
    (p : NoiseIndex n j) (v : Vector) :
    mask D (Pi.single p v) = if p ∈ D then Pi.single p v else 0 := by
  funext i
  by_cases hi : i = p
  · subst i
    by_cases hp : p ∈ D <;> simp [mask_apply, hp]
  · by_cases hp : p ∈ D <;> simp [mask_apply, hi, hp]

private lemma stationaryForcing_single_le {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3)
    (p : Complement n j S) (u : S) (v : Vector) :
    |stationaryForcing n j β α S (Pi.single u v) k p| ≤
      ∑ f : FactorIndex n j, if p.val ∈ factorSupport n j f ∧ u.val ∈ factorSupport n j f
        then 2 * factorFourthBudget * ‖v‖ else 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ k
  have he : ‖e‖ = 1 := by simp [e]
  have heq : axisField k (Pi.single p 1) = Pi.single p e := by
    funext i
    by_cases hi : i = p <;> simp [axisField, e, hi]
  have hp : complementL S (Pi.single p e) = Pi.single p.val e :=
    join_complement_single S p e
  unfold stationaryForcing
  rw [heq, selected_score_mixed, hp, join_retained_single, map_zero, chart_hessian_sum]
  have hb : 0 < β := by linarith
  rw [abs_div, abs_neg, abs_of_pos hb]
  apply (div_le_iff₀ hb).mpr
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro f _
  have hh := factor_second_mixed n j (by linarith : 0 ≤ α) hα8 hβ f
    (Pi.single p.val e) (Pi.single u.val v)
  rw [mask_spike, mask_spike] at hh
  by_cases hp : p.val ∈ factorSupport n j f <;>
    by_cases hu : u.val ∈ factorSupport n j f <;>
      simp only [hp, hu, true_and, false_and, ite_true, ite_false, Pi.norm_single, norm_zero, he,
        mul_zero, zero_mul, mul_one] at hh ⊢
  · exact hh.trans_eq (by ring)
  · exact hh
  · exact hh
  · exact hh

private lemma stationaryForcing_single_sum {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3) (u : S) (v : Vector) :
    (∑ p : Complement n j S, |stationaryForcing n j β α S (Pi.single u v) k p|) ≤
      2 * 33 * 67 * factorFourthBudget * ‖v‖ := by
  let C := 2 * factorFourthBudget * ‖v‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity [factorFourthBudget_pos]
  calc
    _ ≤ ∑ p : Complement n j S, ∑ f : FactorIndex n j,
        if p.val ∈ factorSupport n j f ∧ u.val ∈ factorSupport n j f then C else 0 :=
      sum_le_sum (fun p _ => stationaryForcing_single_le hα hα8 hβ n j S k p u v)
    _ = ∑ f : FactorIndex n j, ∑ p : Complement n j S,
        if p.val ∈ factorSupport n j f ∧ u.val ∈ factorSupport n j f then C else 0 :=
      sum_comm
    _ ≤ ∑ f : FactorIndex n j, if u.val ∈ factorSupport n j f then 33 * C else 0 := by
      apply sum_le_sum
      intro f _
      by_cases hu : u.val ∈ factorSupport n j f
      · simp only [hu, and_true, ite_true]
        calc
          _ ≤ ∑ p : NoiseIndex n j, if p ∈ factorSupport n j f then C else 0 := by
            let w (p : NoiseIndex n j) := if p ∈ factorSupport n j f then C else 0
            change (∑ p : Complement n j S, w p.val) ≤ ∑ p, w p
            rw [← Finset.sum_subtype Sᶜ (fun _ => mem_compl)]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ =>
              ite_nonneg hC le_rfl)
          _ = ((factorSupport n j f).card : ℝ) * C := by
            rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_factorSupport_le n j f) hC
      · simp [hu]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right (by exact_mod_cast factor_incidence_le n j u.val :
        ((univ.filter (fun f : FactorIndex n j => u.val ∈ factorSupport n j f)).card : ℝ) ≤ 67)
        (by positivity : 0 ≤ 33 * C)
      exact h.trans_eq (by dsimp only [C]; ring)

private lemma stationaryForcing_single_zero {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (k : Fin 3)
    (p : Complement n j S) (u : S) (v : Vector)
    (hd : 4 < dist (origin n j p.val) (origin n j u.val)) :
    stationaryForcing n j β α S (Pi.single u v) k p = 0 := by
  have h := stationaryForcing_single_le hα hα8 hβ n j S k p u v
  have he (f : FactorIndex n j) :
      ¬ (p.val ∈ factorSupport n j f ∧ u.val ∈ factorSupport n j f) :=
    fun hf => hd.not_ge (factorSupport_distance n j f _ _ hf.1 hf.2)
  simp only [he, ite_false, sum_const_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- The fixed-depth prefactor for the localized stationary shift. -/
def stationaryShiftPrefactor (α : ℝ) (j : ℕ) : ℝ :=
  6 * 33 * 67 * factorFourthBudget * inversePrefactor α j *
    Real.exp (4 * inverseRate α j)

/-- A single selected source produces an exponentially localized
stationary shift under the actual finite-coupling regularized Hessian. -/
theorem stationary_shift_coordinate_decay {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (u : S) (v : Vector)
    (m : Complement n j S → Vector) (hm : Stationary n j β α S (Pi.single u v) m)
    (i : Complement n j S) :
    ‖m i‖ ≤
      stationaryShiftPrefactor α j * ‖v‖ *
      Real.exp (-inverseRate α j * dist (origin n j i.val) (origin n j u.val)) := by
  let η := inverseRate α j
  let D := inversePrefactor α j
  let d (p q : NoiseIndex n j) := dist (origin n j p) (origin n j q)
  have hαp : 0 < α := by linarith
  have hη := inverseRate_pos hαp j
  have hD := inversePrefactor_pos hαp j
  let K := D * Real.exp (4 * η) * Real.exp (-η * d i.val u.val)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcolour (k : Fin 3) : |m i k| ≤
      K * (2 * 33 * 67 * factorFourthBudget * ‖v‖) := by
    let F := stationaryForcing n j β α S (Pi.single u v) k
    have h := congrFun (stationary_eq_inverse hα hα8 hβ n j S (Pi.single u v) m hm k) i
    change (m i k : ℂ) = ∑ p, (precision n j β α S k)⁻¹ i p * (F p : ℂ) at h
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ p : Complement n j S, K * |F p| := by
        apply sum_le_sum
        intro p _
        by_cases hp : d p.val u.val ≤ 4
        · have hd : d i.val u.val ≤ d i.val p.val + d p.val u.val :=
            dist_triangle _ _ _
          have he : -η * d i.val p.val ≤ 4 * η - η * d i.val u.val := by
            nlinarith only [mul_le_mul_of_nonneg_left hd hη.le,
              mul_le_mul_of_nonneg_left hp hη.le]
          have hi := (precision_inverse_exp hα hα8 hβ n j S k i p).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hD.le)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact hi.trans_eq (by dsimp only [K,D]; rw [sub_eq_add_neg, Real.exp_add]; ring)
        · have hz : F p = 0 :=
            stationaryForcing_single_zero hα hα8 hβ n j S k p u v (lt_of_not_ge hp)
          simp [hz]
      _ = K * ∑ p : Complement n j S, |F p| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (stationaryForcing_single_sum hα hα8 hβ n j S k u v) hK
  have hmvec : m i = ∑ k : Fin 3, m i k • EuclideanSpace.basisFun (Fin 3) ℝ k := by
    ext k
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  calc
    ‖m i‖ ≤ ∑ k : Fin 3, |m i k| := by
      conv_lhs => rw [hmvec]
      simpa only [norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one] using
        norm_sum_le (univ : Finset (Fin 3)) (fun k => m i k • EuclideanSpace.basisFun (Fin 3) ℝ k)
    _ ≤ ∑ _ : Fin 3, K * (2 * 33 * 67 * factorFourthBudget * ‖v‖) :=
      sum_le_sum (fun k _ => hcolour k)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat]
      dsimp only [K,D,η,d,stationaryShiftPrefactor]
      ring


open WilsonCurrentHessianRemainder (chartFactor_second_bound complement_amplitudeField)
open WilsonCurrentScoreRemainder (masked_chart_small)
open WilsonKernelGlobalJets (chartFactor_second_global globalFactorBudget globalFactorBudget_pos)
open WilsonHistoryCollarConcentration (logSourceRate selectedLogMass noiseSourceEntropy zero_fiber_log_mass_source
  shellBudget_nonneg)
open WilsonHaarCorrectionMoments (amplitude_bounds law_root_bound)

private lemma chartFactor_hessian_thermal {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (f : FactorIndex n j)
    (B : Complement n j S → Vector) (hB : ∀ i, ‖B i‖ ≤ Real.pi) :
    ‖iteratedFDeriv ℝ 2 (chartFactor n j β α 1 f)
        (mask (factorSupport n j f) (complementL S B))‖ ≤
      (2 * β * (factorFourthBudget + globalFactorBudget /
        (logSourceRate α j * (1/66 : ℝ)^2))) *
      Real.exp (logSourceRate α j * β * selectedLogMass S (factorSupport n j f) B) := by
  let D := factorSupport n j f
  let X := complementL S B
  let r : ℝ := 1/66
  let σ := logSourceRate α j
  let E := Real.exp (σ * β * selectedLogMass S D B)
  have hσ : 0 < σ := logSourceRate_pos hα j
  have hr : 0 < r := by norm_num [r]
  have hb : 0 < β := by linarith
  have hM0 : 0 ≤ selectedLogMass S D B := sum_nonneg (fun _ _ => sq_nonneg _)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have ha : 0 ≤ globalFactorBudget / (σ*r^2) := by positivity [globalFactorBudget_pos]
  change ‖iteratedFDeriv ℝ 2 (chartFactor n j β α 1 f) (mask D X)‖ ≤
    (2*β*(factorFourthBudget+globalFactorBudget/(σ*r^2)))*E
  by_cases hsmall : ∀ i ∈ D, ‖X i‖ ≤ r
  · have h := chartFactor_second_bound n hα.le hα8 hβ j 1 (mask D X)
      (masked_chart_small n j D X hsmall) f
    have hh := mul_le_mul_of_nonneg_left hE
      (by positivity [factorFourthBudget_pos] : 0 ≤ 2*β*factorFourthBudget)
    have hβ2 : 0 ≤ 2*β := by positivity
    have hh2 := mul_nonneg (mul_nonneg hβ2 ha) (le_trans zero_le_one hE)
    exact h.trans (by nlinarith only [hh, hh2])
  · have hX := complement_principal n j S B hB
    have hBall (i : NoiseIndex n j) : ‖mask D X i‖ ≤ Real.pi := by
      by_cases hi : i ∈ D
      · simpa only [mask_apply, ite_eq_left hi] using hX i
      · simp [mask_apply, hi, Real.pi_pos.le]
    have h := chartFactor_second_global n hα.le hα8 hβ j 1 (mask D X) hBall f
    push Not at hsmall
    obtain ⟨i, hi, hbig⟩ := hsmall
    have hM : r^2 ≤ selectedLogMass S D B :=
      (pow_le_pow_left₀ hr.le hbig.le 2).trans (single_le_sum (fun i _ => sq_nonneg ‖X i‖) hi)
    have hE' : σ*β*r^2 ≤ E :=
      (mul_le_mul_of_nonneg_left hM (mul_nonneg hσ.le hb.le)).trans
        (by dsimp only [E]; linarith only [Real.add_one_le_exp (σ*β*selectedLogMass S D B)])
    have he := mul_le_mul_of_nonneg_left hE'
      (by positivity [globalFactorBudget_pos] : 0 ≤ 2*β*globalFactorBudget/(σ*r^2))
    have heq : 2*β*globalFactorBudget/(σ*r^2)*(σ*β*r^2) = 2*β^2*globalFactorBudget := by
      field_simp [hσ.ne', hr.ne']
    rw [heq, show 2*β*globalFactorBudget/(σ*r^2) =
      2*β*(globalFactorBudget/(σ*r^2)) by ring] at he
    have hpos : 0 ≤ 2*β*factorFourthBudget := by positivity [factorFourthBudget_pos]
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hpay := mul_nonneg hpos hE0
    exact h.trans (by nlinarith only [he, hpay])

/-- A spatial prefactor for the actual signed Ward contact of two selected spikes. -/
def stationaryMixedPrefactor (α : ℝ) (j : ℕ) : ℝ :=
  134 * (factorFourthBudget + globalFactorBudget / (logSourceRate α j * (1/66 : ℝ)^2)) *
    Real.exp (33 * noiseSourceEntropy α j) * stationaryShiftPrefactor α j *
    Real.exp (4 * inverseRate α j)

/-- The mean Ward contact between two selected spikes has spatial decay under
the full pinned Wilson law, with the local bad-factor cost included. -/
theorem mean_stationary_mixed_contact_exp {α β : ℝ}
    (hα : 4 ≤ α) (hα8 : α ≤ 8) (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β) (hβ : 1 ≤ β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (p q : S) (v w : Vector)
    (m : Complement n j S → Vector) (hm : Stationary n j β α S (Pi.single q w) m) :
    |∫ B, fderiv ℝ (compensatedScore n j β α S (Pi.single p v) 0) B (amplitudeField B m)
      ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0| ≤
      β * stationaryMixedPrefactor α j * ‖v‖ * ‖w‖ *
        Real.exp (-inverseRate α j * dist (origin n j p.val) (origin n j q.val)) := by
  let η := inverseRate α j
  let d (i k : NoiseIndex n j) := dist (origin n j i) (origin n j k)
  let L := stationaryShiftPrefactor α j * ‖w‖
  let K := L * Real.exp (4*η) * Real.exp (-η*d p.val q.val)
  let C := factorFourthBudget + globalFactorBudget/(logSourceRate α j * (1/66 : ℝ)^2)
  let X := complementL S
  let H := fiberRawCost n j β α S
  let μ := law H
  let Y := joinSelectedLinear S (Pi.single p v,0)
  let F := compensatedScore n j β α S (Pi.single p v) 0
  let E (f : FactorIndex n j) (B : Complement n j S → Vector) :=
    Real.exp (logSourceRate α j * β * selectedLogMass S (factorSupport n j f) B)
  let k (f : FactorIndex n j) := if p.val ∈ factorSupport n j f then 2*β*C*K*‖v‖ else 0
  have ha : 0 < α := by linarith
  have hη := inverseRate_pos ha j
  have hD := inversePrefactor_pos ha j
  have hσ := logSourceRate_pos ha j
  have hL : 0 ≤ L := by
    dsimp only [L, stationaryShiftPrefactor]
    positivity [factorFourthBudget_pos]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity [factorFourthBudget_pos, globalFactorBudget_pos]
  have hcoef : 0 ≤ 2*β*C*K*‖v‖ := by positivity
  have hk (f : FactorIndex n j) : 0 ≤ k f := ite_nonneg hcoef le_rfl
  have hshift (i : NoiseIndex n j) : ‖X m i‖ ≤ L * Real.exp (-η*d i q.val) := by
    by_cases hi : i ∈ S
    · simp only [X, complementL_apply, dite_eq_left hi, norm_zero]
      positivity
    · have h := stationary_shift_coordinate_decay hα hα8 hβ n j S q w m hm ⟨i,hi⟩
      simpa only [X, complementL_apply, dite_eq_right hi] using h
  have hmask (B : Complement n j S → Vector) (f : FactorIndex n j)
      (hp : p.val ∈ factorSupport n j f) :
      ‖mask (factorSupport n j f) (amplitudeField (X B) (X m))‖ ≤ K := by
    apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro i
    by_cases hi : i ∈ factorSupport n j f
    · rw [mask_apply, ite_eq_left hi]
      change ‖amplitude i (X B) • X m i‖ ≤ K
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (amplitude_bounds i (X B)).1]
      have hn : amplitude i (X B) * ‖X m i‖ ≤ ‖X m i‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (amplitude_bounds i (X B)).2
      apply hn.trans ((hshift i).trans _)
      have hd : d p.val q.val ≤ d p.val i + d i q.val := dist_triangle _ _ _
      have hnear : d p.val i ≤ 4 := factorSupport_distance n j f _ _ hp hi
      have he : -η*d i q.val ≤ 4*η - η*d p.val q.val := by
        linarith only [mul_le_mul_of_nonneg_left hd hη.le, mul_le_mul_of_nonneg_left hnear hη.le]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hL).trans_eq (by
        dsimp only [K,L]
        rw [sub_eq_add_neg, Real.exp_add]
        ring)
    · simp [mask_apply, hi, hK]
  have hY : Y = Pi.single p.val v := join_retained_single S p v
  have hpoint : ∀ᵐ B ∂μ, |fderiv ℝ F B (amplitudeField B m)| ≤
      ∑ f : FactorIndex n j, k f * E f B := by
    filter_upwards [law_root_bound H] with B hB
    change |fderiv ℝ (compensatedScore n j β α S (Pi.single p v) 0) B (amplitudeField B m)| ≤ _
    rw [selected_score_mixed, complement_amplitudeField n j S, chart_hessian_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro f _
    change |hessianProbe (chartFactor n j β α 1 f) (amplitudeField (X B) (X m)) Y (X B)| ≤ _
    have hf := chartFactor_hessian_apply_le n j β α f (X B) (amplitudeField (X B) (X m)) Y
      (chartFactor_hessian_thermal ha hα8 hβ n j S f B hB)
    rw [hY, mask_spike] at hf
    rw [hY]
    by_cases hp : p.val ∈ factorSupport n j f
    · simp only [k, hp, ite_true, Pi.norm_single] at hf ⊢
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmask B f hp) (by
          change 0 ≤ (2*β*C)*E f B
          positivity [Real.exp_pos])) (norm_nonneg v)
      calc
        _ ≤ (2*β*C*E f B)*K*‖v‖ := hf.trans hh
        _ = _ := by ring
    · simpa only [k, hp, ite_false, norm_zero, mul_zero, zero_mul] using hf
  have hAmp : Continuous (fun B : Complement n j S → Vector => amplitudeField B m) := by
    apply continuous_pi
    intro i
    exact (contDiff_amplitude i).continuous.smul continuous_const
  have hF := contDiff_compensatedScore_all n j β α S (Pi.single p v) 0
  have hI : Integrable (fun B => fderiv ℝ F B (amplitudeField B m)) μ :=
    integrable_continuous H _ ((hF.continuous_fderiv (by simp)).clm_apply hAmp)
  have hE (f : FactorIndex n j) : Integrable (E f) μ := by
    apply integrable_continuous H
    unfold E selectedLogMass
    fun_prop
  have hμ : μ = freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0 := law_fiberRawCost n j β α S
  have hEI (f : FactorIndex n j) : (∫ B, E f B ∂μ) ≤
      Real.exp (33*noiseSourceEntropy α j) := by
    rw [hμ]
    apply (zero_fiber_log_mass_source ha j hβd n S _).trans
    have hc : ((factorSupport n j f).card : ℝ) ≤ 33 := by exact_mod_cast card_factorSupport_le n j f
    have hh : 0 ≤ noiseSourceEntropy α j := by
      unfold noiseSourceEntropy
      linarith only [shellBudget_nonneg ha j]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hc hh).trans_eq (mul_comm _ _))
  rw [← hμ]
  change |∫ B, fderiv ℝ F B (amplitudeField B m) ∂μ| ≤ _
  have hbound := (abs_integral_le_integral_abs (μ:=μ) (f:=fun B=>fderiv ℝ F B (amplitudeField B m))).trans
    (integral_mono_ae hI.abs (integrable_finsetSum _ (fun f _ => (hE f).const_mul (k f))) hpoint)
  rw [integral_finsetSum _ (fun f _ => (hE f).const_mul (k f))] at hbound
  simp only [integral_const_mul] at hbound
  refine hbound.trans ((sum_le_sum (fun f (_ : f ∈ univ) =>
    mul_le_mul_of_nonneg_left (hEI f) (hk f))).trans ?_)
  rw [← sum_mul]
  have hsum : (∑f, k f) ≤ 67 * (2*β*C*K*‖v‖) := by
    dsimp only [k]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast factor_incidence_le n j p.val) hcoef
  exact (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq (by
    dsimp only [C, K, L, η, d, stationaryMixedPrefactor]
    ring)


open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open StrongCouplingCrossing (exponentialVolumeBound)

/-- The far part of the Ward contact has a summable row, uniformly in volume
at fixed depth. Unit source directions may vary with the selected root. -/
theorem mean_stationary_mixed_contact_tail {α β : ℝ}
    (hα : 4 ≤ α) (hα8 : α ≤ 8) (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β) (hβ : 1 ≤ β)
    (r : ℝ) (n : ℕ) (S : Finset (NoiseIndex n j)) (p : S) (v : Vector)
    (w : S → Vector) (hw : ∀ q, ‖w q‖ ≤ 1) (m : S → Complement n j S → Vector)
    (hm : ∀ q, Stationary n j β α S (Pi.single q (w q)) (m q)) :
    (∑ q ∈ univ.filter (fun q : S => r < dist (origin n j p.val) (origin n j q.val)),
      |∫ B, fderiv ℝ (compensatedScore n j β α S (Pi.single p v) 0) B (amplitudeField B (m q))
        ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0|) ≤
      (β * stationaryMixedPrefactor α j * ‖v‖ * Real.exp (-inverseRate α j*r/2)) *
        (noiseMultiplicity j * exponentialVolumeBound 4 (inverseRate α j/2)) := by
  let η := inverseRate α j
  let d (q : NoiseIndex n j) := dist (origin n j p.val) (origin n j q)
  let K := β * stationaryMixedPrefactor α j * ‖v‖
  let E (q : NoiseIndex n j) := Real.exp (- (η/2) * d q)
  let U : Finset S := univ.filter (fun q => r < d q.val)
  have ha : 0 < α := by linarith
  have hη : 0 < η := inverseRate_pos ha j
  have hI := inversePrefactor_pos ha j
  have hσ := logSourceRate_pos ha j
  have hK : 0 ≤ K := by
    dsimp only [K, stationaryMixedPrefactor, stationaryShiftPrefactor]
    positivity [factorFourthBudget_pos, globalFactorBudget_pos]
  change (∑ q ∈ U,
      |∫ B, fderiv ℝ (compensatedScore n j β α S (Pi.single p v) 0) B (amplitudeField B (m q))
        ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0|) ≤ _
  have hrow (q : S) (hq : q ∈ U) :
      |∫ B, fderiv ℝ (compensatedScore n j β α S (Pi.single p v) 0) B (amplitudeField B (m q))
        ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0| ≤
      (K * Real.exp (-η*r/2)) * E q.val := by
    have h := mean_stationary_mixed_contact_exp hα hα8 j hβd hβ n S p q v (w q) (m q) (hm q)
    change _ ≤ K * ‖w q‖ * Real.exp (-η*d q.val) at h
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw q) hK) (Real.exp_pos (-η*d q.val)).le
    have hq' : r < d q.val := (mem_filter.mp hq).2
    have he : -η*d q.val ≤ -η*r/2 + -(η/2)*d q.val := by
      nlinarith only [mul_le_mul_of_nonneg_left hq'.le hη.le]
    have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hK
    rw [Real.exp_add, ← mul_assoc] at h₂
    exact h.trans (h₁.trans (by simpa only [mul_one, E] using h₂))
  have hsum : (∑ q ∈ U, E q.val) ≤ noiseMultiplicity j * exponentialVolumeBound 4 (η/2) := by
    calc
      _ ≤ ∑ q : S, E q.val :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => (Real.exp_pos _).le)
      _ ≤ ∑ q : NoiseIndex n j, E q := by
        rw [← Finset.sum_subtype S (fun _ => Iff.rfl)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => (Real.exp_pos _).le)
      _ ≤ _ := sum_exp_origins (by positivity) n j (origin n j p.val)
  exact (sum_le_sum hrow).trans (by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity))

end StationaryLocality

section PinResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing
open SU2WilsonAveragedBlock SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedRegional SU2WilsonAveragedFiniteEnergy SU2WilsonAveragedResolvent
open WilsonCurrentSourceGeometry WilsonBlockElimination CompactTransferGap WilsonPinnedIntegral
open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- The cost increment on the common free coordinates of two Wilson fibers. -/
def regionalPinIncrement (n j : ℕ) (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j) : C(D → SU2,ℝ) :=
  (fixedCost n j β α V).comp ⟨Function.updateFinset ξ D, continuous_updateFinset ξ D⟩ -
    (fixedCost n j β α V).comp ⟨Function.updateFinset ζ D, continuous_updateFinset ζ D⟩

/-- A single prescribed root transmits its cost change only to free roots
within distance four. This holds for the complete normalized kernel cost. -/
theorem regionalPinIncrement_range (n j : ℕ) (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j) (p : NoiseIndex n j)
    (hξζ : ∀ i, i ≠ p → ξ i = ζ i) (u v : D → SU2)
    (huv : ∀ i : D, dist (origin n j p) (origin n j i.val) ≤ 4 → u i = v i) :
    regionalPinIncrement n j β α V D ξ ζ u =
      regionalPinIncrement n j β α V D ξ ζ v := by
  change fixedCost n j β α V (Function.updateFinset ξ D u) -
      fixedCost n j β α V (Function.updateFinset ζ D u) =
    fixedCost n j β α V (Function.updateFinset ξ D v) -
      fixedCost n j β α V (Function.updateFinset ζ D v)
  simp only [fixedCost_eq_sum_factorValue, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  have dep := factorValue_depends n j β α V f
  by_cases hp : p ∈ factorSupport n j f
  · have same (b : NoiseConfig n j) :
        factorValue n j β α V f (Function.updateFinset b D u) =
          factorValue n j β α V f (Function.updateFinset b D v) := by
      apply dep
      intro i hi
      by_cases hD : i ∈ D
      · simp only [Function.updateFinset, dite_eq_left hD]
        exact huv ⟨i,hD⟩ (factorSupport_distance n j f p i hp hi)
      · simp [Function.updateFinset, hD]
    rw [same ξ, same ζ]
  · have same (a : D → SU2) :
        factorValue n j β α V f (Function.updateFinset ξ D a) =
          factorValue n j β α V f (Function.updateFinset ζ D a) := by
      apply dep
      intro i hi
      by_cases hD : i ∈ D
      · simp [Function.updateFinset, hD]
      · simp [Function.updateFinset, hD, hξζ i (fun he => hp (he ▸ hi))]
    simp only [same u, same v, sub_self]

/-- The single-pin cost modulus is uniform in volume and history depth. -/
theorem regionalPinIncrement_abs_le (n j : ℕ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (V : Field n) (D : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j)
    (p : NoiseIndex n j) (hp : p ∉ D) (hξζ : ∀ i, i ≠ p → ξ i = ζ i) (u : D → SU2) :
    |regionalPinIncrement n j β α V D ξ ζ u| ≤
      (6*β+18*(α*β))*‖quaternion (ξ p)-quaternion (ζ p)‖ := by
  change |fixedCost n j β α V (Function.updateFinset ξ D u) -
    fixedCost n j β α V (Function.updateFinset ζ D u)| ≤ _
  apply (fixedCost_l1_bound n j hβ (mul_nonneg hα hβ) V _ _).trans
  rw [sum_eq_single p (fun i _ hi => ?_) (by simp)]
  · simp [Function.updateFinset, hp]
  · by_cases hiD : i ∈ D
    <;> simp [Function.updateFinset, hiD, hξζ i hi]

/-- Exact likelihood reweighting on the common regional coordinates.
An exterior-only constant cancels in the tilted normalizer. -/
theorem regionLaw_pin_tilt (n j : ℕ) (β α : ℝ) (ν : Measure SU2) [IsProbabilityMeasure ν]
    (V : Field n) (D : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j) :
    regionLaw n j β α ν V D ξ =
      (regionLaw n j β α ν V D ζ).tilted (fun u => -regionalPinIncrement n j β α V D ξ ζ u) := by
  let μ := Measure.pi (fun _ : D => ν)
  let A := regionWeight n j β α V D ξ
  let B := regionWeight n j β α V D ζ
  have hA := regionWeight_pos n j β α V D ξ
  have hB := regionWeight_pos n j β α V D ζ
  change normalizedLaw μ A = (normalizedLaw μ B).tilted _
  rw [normalizedLaw_eq_tilted_log _ _ hA, normalizedLaw_eq_tilted_log _ _ hB,
    tilted_tilted]
  · congr 1
    funext u
    change Real.log (A u) = Real.log (B u) - regionalPinIncrement n j β α V D ξ ζ u
    simp only [A, B, regionWeight, fixedWeight, regionalPinIncrement, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.sub_apply, Real.log_exp]
    ring
  · simpa only [Real.exp_log (hB _)] using IntegralKernel.integrable_continuous_fun μ B.continuous


open SU2WilsonAveragedRegionalResponse.ConditionalResponse

private lemma integral_tilted_sub_eq_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Δ F : Ω → ℝ)
    (hF : MemLp F 2 μ) (hE : MemLp (fun u => Real.exp (-Δ u)) 2 μ) :
    (∫ u, F u ∂μ.tilted (fun u => -Δ u)) - (∫ u, F u ∂μ) =
      _root_.ProbabilityTheory.covariance F (fun u => Real.exp (-Δ u)) μ /
        (∫ u, Real.exp (-Δ u) ∂μ) := by
  have hpos : 0 < ∫ u, Real.exp (-Δ u) ∂μ :=
    integral_exp_pos (hE.integrable (by norm_num))
  rw [integral_tilted, _root_.ProbabilityTheory.covariance_eq_sub hF hE]
  simp only [smul_eq_mul, Pi.mul_apply]
  simp_rw [div_mul_eq_mul_div, mul_comm (Real.exp _)]
  rw [integral_div]
  field_simp

/-- Exact finite response to a changed pin. The centered likelihood
insertion retains the normalizing partition in its denominator. -/
theorem regionLaw_pin_response (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    [IsProbabilityMeasure ν] (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ ζ : NoiseConfig n j) (F : C(D → SU2,ℝ)) :
    (∫ u, F u ∂regionLaw n j β α ν V D ξ) - (∫ u, F u ∂regionLaw n j β α ν V D ζ) =
      _root_.ProbabilityTheory.covariance F
        (fun u => Real.exp (-regionalPinIncrement n j β α V D ξ ζ u))
        (regionLaw n j β α ν V D ζ) /
      (∫ u, Real.exp (-regionalPinIncrement n j β α V D ξ ζ u)
        ∂regionLaw n j β α ν V D ζ) := by
  let μ := regionLaw n j β α ν V D ζ
  let Δ := regionalPinIncrement n j β α V D ξ ζ
  let : IsProbabilityMeasure μ := regionLaw_probability n j β α ν V D ζ
  rw [regionLaw_pin_tilt n j β α ν V D ξ ζ]
  apply integral_tilted_sub_eq_covariance μ Δ F
  · obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
    exact MemLp.of_bound F.continuous.measurable.aestronglyMeasurable M
      (ae_of_all _ (fun x => hM x (Set.mem_univ _)))
  · have hcont := Real.continuous_exp.comp Δ.continuous.neg
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.measurable.aestronglyMeasurable M
      (ae_of_all _ (fun x => hM x (Set.mem_univ _)))

/-- A bounded covariance changes by at most six times the product of the
mark bounds and the probability of the removed event. -/
lemma abs_covariance_cond_difference {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (F G : Ω → ℝ)
    (hF : Measurable F) (hG : Measurable G)
    (hFb : ∀ x, |F x| ≤ B) (hGb : ∀ x, |G x| ≤ C) :
    |_root_.ProbabilityTheory.covariance F G μ -
      _root_.ProbabilityTheory.covariance F G (_root_.ProbabilityTheory.cond μ A)| ≤
      6*B*C*μ.real Aᶜ := by
  let ν := _root_.ProbabilityTheory.cond μ A
  have hf : MemLp F 2 μ :=
    MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ (fun x => by simpa using hFb x))
  have hg : MemLp G 2 μ :=
    MemLp.of_bound hG.aestronglyMeasurable C (ae_of_all _ (fun x => by simpa using hGb x))
  have hfg := integral_cond_difference_le μ hA (mul_nonneg hB hC) (fun x => F x*G x)
    (hF.mul hG) (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hFb x) (hGb x) (abs_nonneg _) hB)
  have hdF := integral_cond_difference_le μ hA hB F hF hFb
  have hdG := integral_cond_difference_le μ hA hC G hG hGb
  have hFv := abs_integral_le_bound ν hB F hFb
  have hGμ := abs_integral_le_bound μ hC G hGb
  rw [covariance_eq_sub_zero_or_probability hf hg,
    covariance_eq_sub_zero_or_probability (memLp_cond hf) (memLp_cond hg)]
  change |((∫ x, F x * G x ∂μ)-(∫ x, F x ∂μ)*(∫ x, G x ∂μ)) -
    ((∫ x, F x * G x ∂ν)-(∫ x, F x ∂ν)*(∫ x, G x ∂ν))| ≤ _
  rw [show ∀ a b x y z w : ℝ, (a-x*y)-(b-z*w)=(a-b)-((x-z)*y+z*(y-w)) by
    intro a b x y z w; ring]
  refine (abs_sub _ _).trans ?_
  have hh' : |((∫ x, F x ∂μ)-(∫ x, F x ∂ν))*(∫ x, G x ∂μ) +
      (∫ x, F x ∂ν)*((∫ x, G x ∂μ)-(∫ x, G x ∂ν))| ≤
      2*B*μ.real Aᶜ*C+B*(2*C*μ.real Aᶜ) := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hdF hGμ (abs_nonneg _) (by positivity))
      (mul_le_mul hFv hdG (abs_nonneg _) hB)
  exact (add_le_add hfg hh').trans_eq (by ring)


private lemma pin_tilt_conditioning_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (hμA : 0 < μ.real A) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (F Δ : Ω → ℝ)
    (hF : Measurable F) (hΔ : Measurable Δ) (hFb : ∀ x, |F x| ≤ B)
    (hΔb : ∀ x, |Δ x| ≤ r) :
    |((∫ x, F x ∂μ.tilted (fun x => -Δ x)) - (∫ x, F x ∂μ)) -
      ((∫ x, F x ∂_root_.ProbabilityTheory.cond (μ.tilted (fun x => -Δ x)) A) -
        (∫ x, F x ∂_root_.ProbabilityTheory.cond μ A))| ≤
      B*(6*Real.exp r+4*Real.exp (3*r))*(Real.exp r-1)*μ.real Aᶜ := by
  let ν := _root_.ProbabilityTheory.cond μ A
  let : IsProbabilityMeasure ν := _root_.ProbabilityTheory.cond_isProbabilityMeasure
    (μ := μ) ((ENNReal.toReal_pos_iff.mp hμA).1.ne')
  let E (x : Ω) := Real.exp (-Δ x)
  let G (x : Ω) := E x - 1
  let C := Real.exp r - 1
  let p := μ.real Aᶜ
  have hp : 0 ≤ p := measureReal_nonneg
  have hC : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp hr)
  have hEm : Measurable E := Real.measurable_exp.comp hΔ.neg
  have hGl (x : Ω) : Real.exp (-r) ≤ E x :=
    Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hΔb x)).2])
  have hGu (x : Ω) : E x ≤ Real.exp r :=
    Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hΔb x)).1])
  have hGb (x : Ω) : |G x| ≤ C := by
    have he := Real.add_one_le_exp r
    have hd := Real.add_one_le_exp (-r)
    apply abs_le.mpr
    dsimp only [C,G]
    constructor <;> linarith only [hGl x,hGu x,he,hd]
  have hEabs (x : Ω) : |E x| ≤ Real.exp r := (abs_of_pos (Real.exp_pos _)).trans_le (hGu x)
  have hFm (ν' : Measure Ω) [IsProbabilityMeasure ν'] : MemLp F 2 ν' :=
    MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ (fun x => by simpa using hFb x))
  have hE (ν' : Measure Ω) [IsProbabilityMeasure ν'] : MemLp E 2 ν' :=
    MemLp.of_bound hEm.aestronglyMeasurable (Real.exp r)
      (ae_of_all _ (fun x => by simpa using hEabs x))
  have hG (ν' : Measure Ω) [IsProbabilityMeasure ν'] : MemLp G 2 ν' :=
    MemLp.of_bound (hEm.sub_const 1).aestronglyMeasurable C
      (ae_of_all _ (fun x => by simpa using hGb x))
  let Z (ν' : Measure Ω) := ∫ x, E x ∂ν'
  have hZ (ν' : Measure Ω) [IsProbabilityMeasure ν'] : Real.exp (-r) ≤ Z ν' := by
    have hh := integral_mono (integrable_const (Real.exp (-r)))
      ((hE ν').integrable (by norm_num)) hGl
    simpa only [Z,integral_const,probReal_univ,one_smul] using hh
  have hz (ν' : Measure Ω) [IsProbabilityMeasure ν'] : 0 < Z ν' :=
    (Real.exp_pos _).trans_le (hZ ν')
  have hZA : 0 < ∫ x in A, E x ∂μ := by
    have hh := integral_mono (μ:=μ.restrict A) (integrable_const (Real.exp (-r)))
      ((hE μ).integrable (by norm_num)).integrableOn hGl
    rw [setIntegral_const, smul_eq_mul] at hh
    exact (mul_pos hμA (Real.exp_pos _)).trans_le hh
  have hcond : _root_.ProbabilityTheory.cond (μ.tilted (fun x => -Δ x)) A =
      ν.tilted (fun x => -Δ x) := cond_tilted_eq hΔ.neg hA hμA (hz μ) hZA
  let Q (ν' : Measure Ω) := _root_.ProbabilityTheory.covariance F G ν'
  have hcenter (ν' : Measure Ω) [IsProbabilityMeasure ν'] :
      _root_.ProbabilityTheory.covariance F E ν' = Q ν' := by
    dsimp only [Q,G]
    rw [_root_.ProbabilityTheory.covariance_sub_const_right ((hE ν').integrable (by norm_num))]
  have hQd : |Q μ-Q ν| ≤ 6*B*C*p :=
    abs_covariance_cond_difference μ A hA hB hC F G hF (hEm.sub_const 1) hFb hGb
  have hQν : |Q ν| ≤ 2*B*C := by
    dsimp only [Q]
    rw [_root_.ProbabilityTheory.covariance_eq_sub (hFm ν) (hG ν)]
    change |(∫ x, F x*G x ∂ν)-(∫ x,F x ∂ν)*(∫ x,G x ∂ν)|≤_
    refine (abs_sub _ _).trans ?_
    have hFG := abs_integral_le_bound ν (mul_nonneg hB hC) (fun x => F x*G x)
      (fun x => by rw [abs_mul]; exact mul_le_mul (hFb x) (hGb x) (abs_nonneg _) hB)
    rw [abs_mul]
    linarith only [hFG, mul_le_mul (abs_integral_le_bound ν hB F hFb)
      (abs_integral_le_bound ν hC G hGb) (abs_nonneg _) hB]
  have hZd : |Z ν - Z μ| ≤ 2*Real.exp r*p := by
    rw [abs_sub_comm]
    exact integral_cond_difference_le μ hA (Real.exp_pos _).le E hEm hEabs
  have h_inv (ν' : Measure Ω) [IsProbabilityMeasure ν'] : (Z ν')⁻¹ ≤ Real.exp r := by
    have hh := inv_le_inv₀ (hz ν') (Real.exp_pos (-r))
    simpa only [Real.exp_neg,inv_inv] using hh.mpr (hZ ν')
  rw [hcond, integral_tilted_sub_eq_covariance μ Δ F (hFm μ) (hE μ),
    integral_tilted_sub_eq_covariance ν Δ F (hFm ν) (hE ν)]
  change |_root_.ProbabilityTheory.covariance F E μ/Z μ -
    _root_.ProbabilityTheory.covariance F E ν/Z ν| ≤ _
  rw [hcenter μ,hcenter ν]
  have he : Q μ/Z μ-Q ν/Z ν=(Q μ-Q ν)*(Z μ)⁻¹ +
      Q ν*(Z ν-Z μ)*(Z μ)⁻¹*(Z ν)⁻¹ := by
    field_simp [(hz μ).ne',(hz ν).ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_pos (inv_pos.mpr (hz μ)), abs_of_pos (inv_pos.mpr (hz ν))]
  have h₁ := mul_le_mul hQd (h_inv μ) (inv_nonneg.mpr (hz μ).le) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul (mul_le_mul hQν hZd (abs_nonneg _) (by positivity))
    (h_inv μ) (inv_nonneg.mpr (hz μ).le) (by positivity))
    (h_inv ν) (inv_nonneg.mpr (hz ν).le) (by positivity)
  apply (add_le_add h₁ h₂).trans_eq
  simp only [C,p,show 3*r=r+r+r by ring,Real.exp_add]
  ring



/-- The error from removing a bad event in the exact one-pin response is
proportional to the bad probabilities and to the size of the changed pin.
The coefficient of the chord is independent of spatial volume and depth. -/
theorem regionLaw_pin_conditioning_error (n j : ℕ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (ν : Measure SU2) [IsProbabilityMeasure ν] (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ ζ : NoiseConfig n j) (v : NoiseIndex n j) (hv : v ∉ D)
    (hξζ : ∀ i, i ≠ v → ξ i = ζ i) (A : Set (D → SU2)) (hA : MeasurableSet A)
    (hpositive : 0 < (regionLaw n j β α ν V D ζ).real A) {B : ℝ} (hB : 0 ≤ B)
    (F : (D → SU2) → ℝ) (hF : Measurable F) (hFb : ∀ u, |F u| ≤ B) :
    let μ := regionLaw n j β α ν V D ζ
    let μ' := regionLaw n j β α ν V D ξ
    let r := (6*β+18*(α*β))*‖quaternion (ξ v)-quaternion (ζ v)‖
    |((∫ u, F u ∂μ')-(∫ u, F u ∂μ)) -
      ((∫ u, F u ∂_root_.ProbabilityTheory.cond μ' A)-
        (∫ u, F u ∂_root_.ProbabilityTheory.cond μ A))| ≤
      10*Real.exp 4*B*r*(μ.real Aᶜ+μ'.real Aᶜ) := by
  let μ := regionLaw n j β α ν V D ζ
  let μ' := regionLaw n j β α ν V D ξ
  let r := (6*β+18*(α*β))*‖quaternion (ξ v)-quaternion (ζ v)‖
  let : IsProbabilityMeasure μ := regionLaw_probability n j β α ν V D ζ
  let : IsProbabilityMeasure μ' := regionLaw_probability n j β α ν V D ξ
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  change |((∫ u, F u ∂μ')-(∫ u, F u ∂μ)) -
    ((∫ u, F u ∂_root_.ProbabilityTheory.cond μ' A)-
      (∫ u, F u ∂_root_.ProbabilityTheory.cond μ A))| ≤ _
  by_cases hsmall : r ≤ 1
  · let Δ := regionalPinIncrement n j β α V D ξ ζ
    have he : μ' = μ.tilted (fun u => -Δ u) := regionLaw_pin_tilt n j β α ν V D ξ ζ
    have hb := pin_tilt_conditioning_error μ A hA hpositive hB hr
      F Δ hF Δ.continuous.measurable hFb
      (regionalPinIncrement_abs_le n j hβ hα V D ξ ζ v hv hξζ)
    rw [← he] at hb
    refine hb.trans ?_
    have hz : Real.exp r-1 ≤ r*Real.exp r := by
      have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hp
      nlinarith only [hp]
    have h₁ := Real.exp_le_exp.mpr hsmall
    have h₃ := Real.exp_le_exp.mpr (show 3*r ≤ 3 by linarith)
    have hCoef : 6*Real.exp r+4*Real.exp (3*r) ≤ 10*Real.exp 3 := by
      have h13 := Real.exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 3)
      linarith only [h₁.trans h13,h₃]
    calc
      _ ≤ B*(10*Real.exp 3)*(r*Real.exp 1)*μ.real Aᶜ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hCoef hB)
          (hz.trans (mul_le_mul_of_nonneg_left h₁ hr))
          (sub_nonneg.mpr (Real.one_le_exp hr)) (by positivity)
      _ = 10*Real.exp 4*B*r*μ.real Aᶜ := by
        rw [show (4:ℝ)=3+1 by norm_num,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right measureReal_nonneg) (by positivity)
  · have ha := integral_cond_difference_le μ' hA hB F hF hFb
    have hb := integral_cond_difference_le μ hA hB F hF hFb
    rw [show ∀ a b c d : ℝ, (a-b)-(c-d)=(a-c)-(b-d) by intros; ring]
    refine (abs_sub _ _).trans ((add_le_add ha hb).trans ?_)
    have hr₁ : 1 ≤ r := le_of_lt (lt_of_not_ge hsmall)
    have he : 1 ≤ Real.exp (4:ℝ) := Real.one_le_exp (by norm_num)
    have hm : 2*B ≤ 10*Real.exp 4*B*r := by
      have hx := mul_le_mul he hr₁ (by norm_num : (0:ℝ)≤1) (by positivity)
      nlinarith only [hB, mul_le_mul_of_nonneg_right hx hB]
    have hp : 0 ≤ μ.real Aᶜ+μ'.real Aᶜ := add_nonneg measureReal_nonneg measureReal_nonneg
    calc
      _ = (2*B)*(μ.real Aᶜ+μ'.real Aᶜ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hp

end PinResponse
end Mettapedia.QuantumTheory.YangMills.WilsonCurrentMarginalResponse
