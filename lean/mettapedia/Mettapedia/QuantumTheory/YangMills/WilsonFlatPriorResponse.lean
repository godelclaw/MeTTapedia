/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceTangentLift
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The thermal response of the generated Wilson prior at flat retention

All limits use the full normalized independent-root Haar law of the
actual sixteen-path chain. The last kernel alone contributes to the
retained-field derivative, while the weighting measure keeps the
primitive action and every intermediate kernel and normalizer.

Fix the volume, the history depth, positive alpha, any flat retained
background, and a retained direction A. For t decreasing to zero and
beta = t^(-2), the moments of the retained score divided by sqrt beta
converge to the corresponding tangent Gaussian moments. Its normalized
variance tends to alpha times counting mass minus twice the complete
Gaussian Schur cost, including the dependence on flat holonomy. The mean
contact divided by beta tends to alpha times counting mass. Consequently
the signed generated curvature divided by beta tends to twice the Schur
cost.

At alpha = 4 a nonzero constant direction at the identity is outside the
gauge gradients and saturates the leading contact. In this direction
any eventual upper bound for the unshifted variance strictly below
4 beta times counting mass is false. The limits allow the convergence
threshold to depend on volume, depth, background and direction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff Quaternion InnerProductSpace ENNReal

namespace Mettapedia.QuantumTheory.YangMills.SU2HaarLaplace

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart expChart_zero continuous_expChart
  productJacobian productJacobian_pos logDomain)

variable {ι : Type*} [Fintype ι]

/-- Polynomially growing thermal marks preserve the full Haar Laplace limit.
The growth assumption is in scaled chart coordinates, including points
arbitrarily far from the origin as the temperature tends to zero. -/
theorem tendsto_normalized_scaled_mark (W M : ℝ → C(ι → SU2,ℝ)) {c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (k : ℕ)
    (hW : ∀ β : ℝ, 0 < β → ∀ u, ‖W β u‖ ≤ Real.exp (-β*c*coordinatePotential u))
    (Q P : (ι → Vector) → ℝ)
    (hZ : 0 < ∫ a, Real.exp (-Q a))
    (hQ : ∀ a, Tendsto (fun t : ℝ => W ((t^2)⁻¹) (fun i => expChart (t • a i)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (Real.exp (-Q a))))
    (hP : ∀ a, Tendsto (fun t : ℝ => M ((t^2)⁻¹) (fun i => expChart (t • a i)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (P a)))
    (hB : ∀ t : ℝ, 0 < t → ∀ a, t • a ∈ logDomain ι →
      ‖M ((t^2)⁻¹) (fun i => expChart (t • a i))‖ ≤ K*(1+coordinateMass a)^k) :
    Tendsto (fun t : ℝ => (∫ u, W ((t^2)⁻¹) u*M ((t^2)⁻¹) u)/(∫ u, W ((t^2)⁻¹) u))
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 ((∫ a, Real.exp (-Q a)*P a)/(∫ a, Real.exp (-Q a)))) := by
  let l := 𝓝[Ioi (0:ℝ)] 0
  let J := productJacobian (0 : ι → Vector)
  let d := c/Real.pi^2
  let D := (k.factorial : ℝ)*(d⁻¹)^k*Real.exp d
  let F : ℝ → C(ι → SU2,ℝ) := fun β => W β*M β
  let C := J*K*D
  have hd : 0 < d := div_pos hc (sq_pos_of_pos Real.pi_pos)
  have h0 : (0 : ι → Vector) ∈ logDomain ι := by
    intro i _
    simpa only [Metric.mem_ball,Pi.zero_apply,dist_self] using Real.pi_pos
  have hJ : 0 < J := productJacobian_pos h0
  have ht : ∀ᶠ t : ℝ in l, 0<t := self_mem_nhdsWithin
  have hpow (a : ι → Vector) :
      (1+coordinateMass a)^k ≤ D*Real.exp (d*coordinateMass a) := by
    let x := coordinateMass a
    have hx : 0 ≤ x := sum_nonneg (fun _ _ => sq_nonneg _)
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h := (div_le_iff₀ hf).mp
      (Real.pow_div_factorial_le_exp (d*(1+x)) (by positivity) k)
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg (inv_pos.mpr hd).le k)
    rw [←mul_pow,show (d*(1+x))*d⁻¹=1+x by field_simp] at h'
    refine h'.trans_eq ?_
    simp only [D,mul_add,mul_one,Real.exp_add]
    ring
  have he (t : ℝ) (a : ι → Vector) :
      scaledIntegrand F t a =
        scaledIntegrand W t a*M ((t^2)⁻¹) (fun i => expChart (t • a i)) := by
    by_cases h : t • a ∈ logDomain ι
    · simp only [scaledIntegrand,chartIntegrand,Set.indicator_of_mem h,F,
        ContinuousMap.mul_apply,Pi.smul_apply,mul_assoc]
    · simp only [scaledIntegrand,chartIntegrand,Set.indicator_of_notMem h,zero_mul]
  have hdom (t : ℝ) (ht : 0<t) (a : ι → Vector) :
      ‖scaledIntegrand F t a‖ ≤ C*Real.exp (-d*coordinateMass a) := by
    by_cases h : t • a ∈ logDomain ι
    · rw [he,norm_mul]
      refine (mul_le_mul (scaledIntegrand_norm_le W hc hW ht a) (hB t ht a h)
        (norm_nonneg _) (mul_nonneg hJ.le (Real.exp_nonneg _))).trans ?_
      have hmul := mul_le_mul_of_nonneg_left (hpow a)
        (show 0 ≤ J*Real.exp (-(2*c/Real.pi^2)*coordinateMass a)*K by positivity)
      calc
        _ = (J*Real.exp (-(2*c/Real.pi^2)*coordinateMass a)*K)*(1+coordinateMass a)^k := by ring
        _ ≤ _ := hmul
        _ = _ := by
          calc
            _ = J*K*D*(Real.exp (-(2*c/Real.pi^2)*coordinateMass a)*
              Real.exp (d*coordinateMass a)) := by ring
            _ = _ := by
              rw [←Real.exp_add]
              congr 1
              dsimp only [d]
              ring
    · simp only [scaledIntegrand,chartIntegrand,Set.indicator_of_notMem h,norm_zero]
      exact mul_nonneg (by dsimp only [C,D]; positivity) (Real.exp_nonneg _)
  have hjac (a : ι → Vector) :
      Tendsto (fun t : ℝ => productJacobian (t • a)) l (𝓝 J) := by
    have hs : Tendsto (fun t : ℝ => t • a) l (𝓝 (0:ι → Vector)) := by
      simpa only [zero_smul,id_eq] using
        ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0:ℝ)) (𝓝 0)).smul
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => a) (𝓝 0) (𝓝 a))).mono_left nhdsWithin_le_nhds
    exact (show Continuous (fun a : ι → Vector => productJacobian a) by
      unfold productJacobian; fun_prop).continuousAt.tendsto.comp hs
  have hlim (a : ι → Vector) :
      Tendsto (fun t : ℝ => scaledIntegrand F t a) l (𝓝 (J*(Real.exp (-Q a)*P a))) := by
    have hl := (hjac a).mul ((hQ a).mul (hP a))
    refine hl.congr' ?_
    filter_upwards [(logDomain_smul_eventually a).filter_mono nhdsWithin_le_nhds] with t h
    simp only [scaledIntegrand,chartIntegrand,Set.indicator_of_mem h,F,
      ContinuousMap.mul_apply,Pi.smul_apply]
  have hI := tendsto_integral_filter_of_dominated_convergence
    (fun a : ι → Vector => C*Real.exp (-d*coordinateMass a))
    (Eventually.of_forall (fun t => (scaledIntegrand_measurable F t).aestronglyMeasurable))
    (ht.mono (fun t ht => ae_of_all _ (hdom t ht)))
    ((integrable_coordinate_gaussian hd).const_mul C) (ae_of_all _ hlim)
  simp only [integral_const_mul] at hI
  have hN : Tendsto (fun t : ℝ => (t^Module.finrank ℝ (ι → Vector))⁻¹*
      (∫ u, W ((t^2)⁻¹) u*M ((t^2)⁻¹) u)) l
      (𝓝 (J*(∫ a, Real.exp (-Q a)*P a))) :=
    hI.congr' (ht.mono (fun t ht => integral_scaledIntegrand F ht))
  have h := hN.div (tendsto_scaled_integral W hc hW Q hQ) (mul_pos hJ hZ).ne'
  rw [mul_div_mul_left _ _ hJ.ne'] at h
  refine h.congr' (ht.mono (fun t ht => ?_))
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ ht.ne'))

private theorem norm_le_one_add_coordinateMass (a : ι → Vector) :
    ‖a‖ ≤ 1+coordinateMass a := by
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 1+coordinateMass a from
    le_trans zero_le_one (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)))).mpr
  intro i
  have hi : ‖a i‖^2 ≤ coordinateMass a :=
    single_le_sum (fun k _ => sq_nonneg ‖a k‖) (mem_univ i)
  nlinarith only [hi,sq_nonneg (‖a i‖-1)]

private theorem norm_chart_mark_le (M : C(ι→SU2,ℝ))
    (hM0 : M 1 = 0)
    (hM : DifferentiableAt ℝ (fun a : ι→Vector => M (fun i => expChart (a i))) 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ι→Vector, ‖M (fun i => expChart (a i))‖ ≤ K*‖a‖ := by
  let f (a : ι→Vector) := M (fun i => expChart (a i))
  have he : (fun i : ι => expChart ((0 : ι→Vector) i)) = 1 := by
    funext i
    simp only [Pi.zero_apply,Pi.one_apply,expChart_zero]
  have hf0 : f 0 = 0 := (congrArg M he).trans hM0
  have hf : DifferentiableAt ℝ f 0 := hM
  obtain ⟨K,hK,hbig⟩ := hf.isBigO_sub.exists_nonneg
  have hb : ∀ᶠ a : (ι→Vector) in 𝓝 (0:ι→Vector), ‖f a‖ ≤ K*‖a‖ := by
    simpa only [hf0,sub_zero] using hbig.bound
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨max K (‖M‖/r),hK.trans (le_max_left _ _),fun a => ?_⟩
  by_cases ha : ‖a‖ < r
  · exact (hrb (by simpa only [Metric.mem_ball,dist_zero_right] using ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a))
  · calc
      _ ≤ ‖M‖ := M.norm_coe_le_norm _
      _ = (‖M‖/r)*r := by field_simp
      _ ≤ (‖M‖/r)*‖a‖ := mul_le_mul_of_nonneg_left (le_of_not_gt ha) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Moments of a centered smooth Haar mark converge after thermal scaling.
The normalization is the original compact Haar partition. -/
theorem tendsto_normalized_scaled_power (W : ℝ → C(ι→SU2,ℝ))
    (M : C(ι→SU2,ℝ)) {c : ℝ} (hc : 0<c) (k : ℕ)
    (hW : ∀ β : ℝ, 0<β → ∀ u, ‖W β u‖ ≤ Real.exp (-β*c*coordinatePotential u))
    (Q : (ι→Vector)→ℝ) (hZ : 0<∫ a, Real.exp (-Q a))
    (hQ : ∀ a, Tendsto (fun t : ℝ => W ((t^2)⁻¹) (fun i => expChart (t • a i)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (Real.exp (-Q a))))
    (hM0 : M 1=0)
    (hM : DifferentiableAt ℝ (fun a : ι→Vector => M (fun i => expChart (a i))) 0) :
    let L := fderiv ℝ (fun a : ι→Vector => M (fun i => expChart (a i))) 0
    Tendsto (fun t : ℝ => (∫ u, W ((t^2)⁻¹) u*(t⁻¹*M u)^k)/(∫ u, W ((t^2)⁻¹) u))
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 ((∫ a, Real.exp (-Q a)*(L a)^k)/(∫ a, Real.exp (-Q a)))) := by
  intro L
  let f : (ι→Vector)→ℝ := fun a => M (fun i => expChart (a i))
  let T : ℝ→C(ι→SU2,ℝ) := fun β => ⟨fun u => (Real.sqrt β*M u)^k,
    (M.continuous.const_mul (Real.sqrt β)).pow k⟩
  obtain ⟨K,hK,hB⟩ := norm_chart_mark_le M hM0 hM
  have he : (fun i : ι => expChart ((0 : ι→Vector) i)) = 1 := by
    funext i
    simp only [Pi.zero_apply,Pi.one_apply,expChart_zero]
  have h0 : f 0=0 := (congrArg M he).trans hM0
  have hS {t : ℝ} (ht : 0<t) : Real.sqrt ((t^2)⁻¹)=t⁻¹ := by
    rw [Real.sqrt_inv,Real.sqrt_sq_eq_abs,abs_of_pos ht]
  have hlim (a : ι→Vector) : Tendsto (fun t : ℝ => T ((t^2)⁻¹) (fun i => expChart (t • a i)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 ((L a)^k)) := by
    have hc : HasDerivAt (fun t : ℝ => t • a) a 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const a
    have hf : HasFDerivAt f L ((fun t : ℝ => t • a) 0) := by
      simpa only [zero_smul] using (hM.hasFDerivAt : HasFDerivAt f L 0)
    have h1 : HasDerivAt (fun t : ℝ => f (t • a)) (L a) 0 := by
      have h := hf.comp_hasDerivAt 0 hc
      simpa only [Function.comp_def] using h
    refine (h1.tendsto_slope_zero_right.pow k).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    simp only [T,ContinuousMap.coe_mk,hS ht,smul_eq_mul,zero_smul,h0,sub_zero,f,Pi.smul_apply,zero_add]
  have hh (t : ℝ) (ht : 0<t) (a : ι→Vector) (_ : t • a ∈ logDomain ι) :
      ‖T ((t^2)⁻¹) (fun i => expChart (t • a i))‖ ≤ K^k*(1+coordinateMass a)^k := by
    have h := hB (t • a)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
    have hp := mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le
    have hp' : t⁻¹*‖f (t • a)‖ ≤ K*(1+coordinateMass a) := by
      have hcancel : t⁻¹*(K*(t*‖a‖))=K*‖a‖ := by field_simp
      exact (hp.trans_eq hcancel).trans
        (mul_le_mul_of_nonneg_left (norm_le_one_add_coordinateMass a) hK)
    simp only [T,ContinuousMap.coe_mk,hS ht,norm_pow,norm_mul,Real.norm_eq_abs,abs_inv,abs_of_pos ht]
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr ht).le (abs_nonneg _)) hp' k
  refine (tendsto_normalized_scaled_mark W T hc (pow_nonneg hK k) k hW Q (fun a => (L a)^k)
    hZ hQ hlim hh).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  simp only [T,ContinuousMap.coe_mk,hS ht]

end Mettapedia.QuantumTheory.YangMills.SU2HaarLaplace

namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatPriorResponse

open StrongCouplingCrossing (Link)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector quaternion imaginary expChart expChart_zero)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRooted (rootedSection RootConfig rootedChart continuous_rootedSection)
open SU2WilsonAveragedPaths (mean continuous_mean)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedFixedRoot (fixedWeight fixedNoiseRate fixedNoiseRate_pos fixedWeight_potential_bound
  fixedTangentAction fixedTangentPartition fixedTangentPartition_pos tendsto_fixedCost_tangent)
open SU2WilsonAveragedFiniteEnergy (fixedLaw fixedWeight_pos)
open SU2HaarLaplace (coordinateMass tendsto_normalized_scaled_mark tendsto_normalized_scaled_power)
open WilsonBoundaryScoreForcing (coarsestIndex coarsestL coarsestL_apply boundaryScore linkScore
  contDiff_boundaryScore actual_score_eq)
open WilsonHaarSchurResponse (CoarseTangent)
open WilsonFlatKineticElimination (rootBlockL noiseRows retainedRows generatedQuadratic)
open WilsonBlockElimination (integral_normalizedLaw expectation)

/-- The retained score divided by the starting inverse coupling,
evaluated on the same full independent-root Haar history. -/
def retainedScore (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n) :
    C(NoiseConfig n j,ℝ) :=
  ⟨fun u => ∑ l : Link 4 n, -α*⟪imaginary (A l)*quaternion (V l),
      mean (rootedSection n V (fun i => u (coarsestIndex n j i))) l⟫_ℝ, by
    have hU : Continuous (fun u : NoiseConfig n j =>
        rootedSection n V (fun i => u (coarsestIndex n j i))) :=
      (continuous_rootedSection n V).comp (continuous_pi (fun i => continuous_apply (coarsestIndex n j i)))
    exact continuous_finsetSum _ (fun l _ =>
      (continuous_const.inner ((continuous_mean l).comp hU)).const_mul _)⟩

theorem retainedScore_chart (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n) :
    (fun B : HistoryTangent n j => retainedScore n j α V A (fun i => expChart (B i))) =
      boundaryScore n α V A ∘ coarsestL n j := by
  funext B
  simp only [retainedScore,ContinuousMap.coe_mk,Function.comp_apply,boundaryScore,linkScore,
    rootedChart,coarsestL_apply]

theorem retainedScore_zero {α : ℝ} (hα : 0 ≤ α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n) :
    retainedScore n j α V A 1 = 0 := by
  have h := congrFun (retainedScore_chart n j α V A) (0 : HistoryTangent n j)
  rw [show (fun i : NoiseIndex n j => expChart ((0 : HistoryTangent n j) i)) = 1 by
    funext i; simp only [Pi.zero_apply,expChart_zero,Pi.one_apply]] at h
  rw [h]
  have hf := actual_score_eq n j 1 α V A 0
  rw [mul_one] at hf
  exact hf.symm.trans (WilsonHaarSchurResponse.score_zero hα zero_le_one n j V hV A 0)

/-- The derivative of the actual adjacent path score in the full history
coordinates. Its dependence is through the coarsest fine roots. -/
def tangentScore (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n) :
    HistoryTangent n j →L[ℝ] ℝ :=
  fderiv ℝ (fun B : HistoryTangent n j => retainedScore n j α V A (fun i => expChart (B i))) 0

/-- The true posterior moments at fixed finite volume and history depth
converge to the moments of the linearized retained score. The
denominator is the full rooted Haar integral. -/
theorem tendsto_retainedScore_moment {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : CoarseTangent n) (k : ℕ) :
    Tendsto (fun t : ℝ => ∫ u, (t⁻¹*retainedScore n j α V A u)^k
      ∂fixedLaw n j ((t^2)⁻¹) α V)
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 ((∫ B, Real.exp (-fixedTangentAction n j α V B)*(tangentScore n j α V A B)^k)/
        fixedTangentPartition n j α V)) := by
  let W := fun β => fixedWeight n j β α V
  let S := retainedScore n j α V A
  have ht : ∀ B, Tendsto (fun t : ℝ => W ((t^2)⁻¹) (fun i => expChart (t • B i)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (Real.exp (-fixedTangentAction n j α V B))) := by
    intro B
    exact (tendsto_fixedCost_tangent hα n j V hV B).neg.rexp
  have hS : DifferentiableAt ℝ (fun B : HistoryTangent n j => S (fun i => expChart (B i))) 0 := by
    rw [show (fun B : HistoryTangent n j => S (fun i => expChart (B i))) =
      boundaryScore n α V A ∘ coarsestL n j from retainedScore_chart n j α V A]
    exact (((contDiff_boundaryScore n α V A).differentiable (by simp)).comp
      (coarsestL n j).differentiable).differentiableAt
  have h := tendsto_normalized_scaled_power W S (fixedNoiseRate_pos hα j) k
    (fun _ hβ u => fixedWeight_potential_bound hα hβ n j V u)
    (fixedTangentAction n j α V) (fixedTangentPartition_pos hα n j V hV) ht
    (retainedScore_zero hα.le n j V hV A) hS
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    let F : C(NoiseConfig n j,ℝ) := ⟨fun u => (t⁻¹*S u)^k, (S.continuous.const_mul _).pow k⟩
    exact (integral_normalizedLaw volume _ (fixedWeight_pos n j ((t^2)⁻¹) α V) F).symm)


open WilsonFlatKineticElimination (penaltyL retainedL_apply rowL finestL curlL oldL newL referenceFamily_flat)
open SU2WilsonAveragedFixedRoot (referenceFamily)
open SU2WilsonAveragedGaussian (PenaltyRow RowIndex)
open WilsonDyadicGeometry (scaleIndex)
open SU2WilsonAveragedRooted (Tangent contDiff_mean_rootedChart)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open SU2WilsonCoordinates (quaternion_mul quaternion_one norm_quaternion)

private theorem inner_right_unit (p q r : ℍ) (hr : ‖r‖=1) :
    ⟪p*r,q*r⟫_ℝ = ⟪p,q⟫_ℝ := by
  have h := norm_add_sq_real (p*r) (q*r)
  rw [←add_mul,norm_mul,norm_mul,norm_mul,hr,mul_one,mul_one,mul_one] at h
  linarith only [h,norm_add_sq_real p q]

private theorem inner_retained_direction (a : Vector) (v : SU2) (z : ℍ) :
    ⟪imaginary a*quaternion v,z⟫_ℝ =
      ⟪imaginary a,z*star (quaternion v)⟫_ℝ := by
  have h := inner_right_unit (imaginary a) (z*star (quaternion v)) (quaternion v) (norm_quaternion v)
  rw [mul_assoc,←quaternion_inv_star,←quaternion_mul,inv_mul_cancel,quaternion_one,mul_one] at h
  simpa only [quaternion_inv_star] using h

private theorem tangentScore_eq_sum (n j : ℕ) (α : ℝ) (V : Field n)
    (A : CoarseTangent n) (B : HistoryTangent n j) :
    tangentScore n j α V A B =
      -α * ∑ l, ⟪imaginary (A l),rootBlockL n V (coarsestL n j B) l⟫_ℝ := by
  let T := coarsestL n j B
  let F := fun B : HistoryTangent n j => retainedScore n j α V A (fun i => expChart (B i))
  have hc : Differentiable ℝ F := by
    rw [show F = boundaryScore n α V A ∘ coarsestL n j from retainedScore_chart n j α V A]
    exact ((contDiff_boundaryScore n α V A).differentiable (by simp)).comp (coarsestL n j).differentiable
  have hd := SU2WilsonAveragedSmallFieldHessian.deriv_ray hc (0 : HistoryTangent n j) B 0
  simp only [zero_smul,add_zero] at hd
  have h (l : Link 4 n) :
      HasDerivAt (fun t : ℝ => mean (rootedChart n V (t • T)) l)
        ((fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0) T) 0 := by
    have hf : HasFDerivAt (fun b : Tangent n => mean (rootedChart n V b) l)
        (fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0)
        ((fun t : ℝ => t • T) 0) := by
      simpa only [zero_smul] using (((contDiff_mean_rootedChart n V l).differentiable (by simp)) 0).hasFDerivAt
    have hs : HasDerivAt (fun t : ℝ => t • T) T 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const T
    simpa only [Function.comp_def] using hf.comp_hasDerivAt 0 hs
  have hscore (l : Link 4 n) :
      HasDerivAt (fun t : ℝ => linkScore n α V A l (t • T))
        (-α*⟪imaginary (A l),rootBlockL n V T l⟫_ℝ) 0 := by
    have hh := ((hasDerivAt_const (x := (0:ℝ)) (imaginary (A l)*quaternion (V l))).inner ℝ
      (h l)).const_mul (-α)
    simpa only [linkScore,inner_zero_left,zero_add,add_zero,inner_retained_direction,rootBlockL,
      LinearMap.coe_mk,AddHom.coe_mk] using hh
  have hres := (HasDerivAt.sum (fun l (_ : l ∈ (univ : Finset (Link 4 n))) => hscore l)).deriv
  rw [show (∑ l : Link 4 n, fun t : ℝ => linkScore n α V A l (t • T)) =
    (fun t => boundaryScore n α V A (t • T)) by
      funext t
      simp only [Finset.sum_apply,boundaryScore]] at hres
  rw [←mul_sum] at hres
  change fderiv ℝ F 0 B = _
  rw [←hd]
  have he (t : ℝ) : F (0+t • B) = boundaryScore n α V A (t • T) := by
    change retainedScore n j α V A (fun i => expChart ((0+t • B) i)) = _
    rw [congrFun (retainedScore_chart n j α V A) (0+t • B)]
    simp only [Function.comp_apply,zero_add,map_smul,T]
  rw [funext he]
  exact hres

private theorem penalty_retained_inner (n : ℕ) (V : Field n) (A : CoarseTangent n) :
    ∀ j (B : HistoryTangent n j),
      (∑ r : PenaltyRow n j, ⟪penaltyL n V j (A,0) r,penaltyL n V j (0,B) r⟫_ℝ) =
        -(∑ l : Link 4 n, ⟪imaginary (A l),rootBlockL n V (coarsestL n j B) l⟫_ℝ) := by
  intro j
  induction j with
  | zero =>
    intro B
    have h0 : coarsestL n 0 B = B := rfl
    rw [h0,←sum_neg_distrib]
    apply sum_congr rfl
    intro l hl
    change ⟪imaginary (A l)-rootBlockL n V 0 l,
      imaginary ((0 : CoarseTangent n) l)-rootBlockL n V B l⟫_ℝ =
      -⟪imaginary (A l),rootBlockL n V B l⟫_ℝ
    simp only [map_zero,Pi.zero_apply,sub_zero,zero_sub,inner_neg_right]
  | succ j ih =>
    intro B
    change (∑ r : Link 4 (scaleIndex n (j+1)) ⊕ PenaltyRow n j,
      ⟪penaltyL n V (j+1) (A,0) r,penaltyL n V (j+1) (0,B) r⟫_ℝ) = _
    rw [Fintype.sum_sum_type]
    have he : coarsestL n (j+1) B = coarsestL n j (fun i => B (.inl i)) := rfl
    rw [he,←ih (fun i => B (.inl i))]
    have hzero (l : Link 4 (scaleIndex n (j+1))) : penaltyL n V (j+1) (A,0) (.inl l) = 0 := by
      change finestL n j 0 l-rootBlockL (scaleIndex n (j+1)) (referenceFamily n V (j+1)) 0 l=0
      simp only [map_zero,Pi.zero_apply,sub_self]
    simp only [hzero,inner_zero_left,sum_const_zero,zero_add]
    rfl

/-- The incoming linear score is the mixed row of the exact joint
Gaussian, with every winding and transverse mode retained. -/
theorem tangentScore_eq_row_inner {α : ℝ} (hα : 0 ≤ α) (n j : ℕ) (V : Field n)
    (A : CoarseTangent n) (B : HistoryTangent n j) :
    tangentScore n j α V A B =
      ⟪retainedRows n j α V A,noiseRows n j α V B⟫_ℝ := by
  rw [tangentScore_eq_sum]
  change _ = ⟪rowL n j α V (A,0),rowL n j α V (0,B)⟫_ℝ
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [rowL,LinearMap.comp_apply,LinearEquiv.coe_coe,WithLp.coe_symm_linearEquiv,
    LinearMap.pi_apply,Sum.elim_inl,Sum.elim_inr,LinearMap.proj_apply,LinearMap.snd_apply,
    LinearMap.smul_apply,map_zero,inner_zero_left,sum_const_zero,zero_add,
    real_inner_smul_left,real_inner_smul_right]
  have hterm (r : PenaltyRow n j) :
      Real.sqrt α*(Real.sqrt α*
        ⟪penaltyL n V j (A,0) r,penaltyL n V j (0,B) r⟫_ℝ) =
        α*⟪penaltyL n V j (A,0) r,penaltyL n V j (0,B) r⟫_ℝ := by
    rw [←mul_assoc,←pow_two,Real.sq_sqrt hα]
  simp_rw [hterm]
  rw [←mul_sum,penalty_retained_inner n V A j B]
  ring


open Mettapedia.Analysis.HilbertQuadraticElimination (eliminated integral_elimination)
open _root_.ProbabilityTheory (mgf integrableExpSet deriv_mgf_zero iteratedDeriv_mgf_zero)

/-- First and second moments of the mixed score of a complete Gaussian row.
The Haar change of origin is exactly the Schur translation. -/
private theorem gaussian_row_moments {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : (ι→Vector) →ₗ[ℝ] E) (b : E) {c : ℝ} (hc : 0 < c)
    (hL : ∀ B, c*coordinateMass B ≤ ‖L B‖^2) :
    let f := fun B => ⟪b,L B⟫_ℝ
    let g := fun B => Real.exp (-‖L B‖^2/2)
    (∫ B, g B*f B) = 0 ∧
      (∫ B, g B*(f B)^2) = (‖b‖^2-eliminated L b)*(∫ B, g B) := by
  intro f g
  let ρ : (ι→Vector) → ℝ≥0∞ := fun B => ENNReal.ofReal (g B)
  let μ := (volume : Measure (ι→Vector)).withDensity ρ
  let D := ‖b‖^2-eliminated L b
  let Z := ∫ B, g B
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hgc : Continuous g := ((hLc.norm.pow 2).neg.div_const 2).rexp
  have hfc : Continuous f := continuous_const.inner hLc
  have hρ : Measurable ρ := hgc.measurable.ennreal_ofReal
  have hρfin : ∀ᵐ B : ι→Vector ∂volume, ρ B < (⊤ : ℝ≥0∞) := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hreal (B : ι→Vector) : (ρ B).toReal = g B :=
    ENNReal.toReal_ofReal (Real.exp_nonneg _)
  have hI (t : ℝ) : Integrable (fun B => Real.exp (t*f B)) μ := by
    rw [show μ = volume.withDensity ρ from rfl,integrable_withDensity_iff hρ hρfin]
    simp only [hreal,g,←Real.exp_add]
    apply ((SU2HaarLaplace.integrable_coordinate_gaussian
      (show 0 < c/4 by positivity)).const_mul (Real.exp (t^2*‖b‖^2))).mono'
    · exact ((hfc.const_mul t).add ((hLc.norm.pow 2).neg.div_const 2)).rexp.aestronglyMeasurable
    · refine ae_of_all _ (fun B => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := abs_real_inner_le_norm b (L B)
      have hm := (le_abs_self (t*f B)).trans
        ((abs_mul t (f B)).trans_le
          (mul_le_mul_of_nonneg_left hh (abs_nonneg _)))
      nlinarith only [hm,sq_nonneg (‖L B‖ / 2 - |t| * ‖b‖),sq_abs t,hL B]
  have hall : integrableExpSet f μ = Set.univ := by
    ext t
    exact iff_true_intro (hI t)
  have hzero : (0 : ℝ) ∈ interior (integrableExpSet f μ) := by rw [hall,interior_univ]; trivial
  have hmgf (t : ℝ) : mgf f μ t=Real.exp (t^2*D/2)*Z := by
    unfold mgf
    rw [show μ = volume.withDensity ρ from rfl,
      integral_withDensity_eq_integral_toReal_smul hρ hρfin]
    simp only [hreal,smul_eq_mul]
    have he (B : ι→Vector) :
        g B*Real.exp (t*f B)=
          Real.exp (t^2*‖b‖^2/2)*Real.exp (-‖L B+(-t) • b‖^2/2) := by
      dsimp only [g,f]
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      rw [neg_smul,←sub_eq_add_neg,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs,real_inner_smul_right,real_inner_comm (L B) b]
      ring
    simp_rw [he]
    rw [integral_const_mul,integral_elimination L ((-t) • b) volume]
    have hscale : eliminated L ((-t) • b)=t^2*eliminated L b := by
      unfold eliminated Mettapedia.Analysis.HilbertQuadraticElimination.residual
      simp only [map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq]
    rw [hscale,←mul_assoc,←Real.exp_add]
    congr 2
    dsimp only [D]
    ring
  have hderiv (t : ℝ) :
      HasDerivAt (fun t : ℝ => Real.exp (t^2*D/2)*Z) ((t*D)*Real.exp (t^2*D/2)*Z) t := by
    have h := ((((hasDerivAt_id t).pow 2).mul_const D).div_const 2).exp.mul_const Z
    convert h using 1 <;> (first | rfl | (simp only [Pi.pow_apply,id_eq]; ring))
  have hfirst := deriv_mgf_zero hzero
  rw [funext hmgf,(hderiv 0).deriv] at hfirst
  simp only [zero_mul] at hfirst
  constructor
  · rw [show μ=volume.withDensity ρ from rfl,integral_withDensity_eq_integral_toReal_smul hρ hρfin] at hfirst
    simpa only [hreal,smul_eq_mul] using hfirst.symm
  · have h₂ := iteratedDeriv_mgf_zero hzero 2
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext hmgf,
      show (deriv fun t : ℝ => Real.exp (t^2*D/2)*Z) =
        fun t : ℝ => (t*D)*Real.exp (t^2*D/2)*Z from funext (fun t => (hderiv t).deriv)] at h₂
    have hpow := ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const D).div_const 2).exp
    have hd := (((hasDerivAt_id (0:ℝ)).mul_const D).mul hpow).mul_const Z
    have he : deriv (fun t : ℝ => (t*D)*Real.exp (t^2*D/2)*Z) 0 = D*Z := by
      have hh := hd.deriv
      simp only [Pi.pow_apply,id_eq,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,
        Real.exp_zero,mul_one,one_mul,add_zero] at hh
      exact hh
    rw [he] at h₂
    rw [show μ=volume.withDensity ρ from rfl,integral_withDensity_eq_integral_toReal_smul hρ hρfin]
      at h₂
    simpa only [hreal,smul_eq_mul,Pi.pow_apply,Z,D] using h₂.symm


open WilsonFlatKineticElimination (noiseRows_norm_sq)
open WilsonFlatKineticBounds (retainedRows_norm_sq)
open _root_.ProbabilityTheory (variance variance_eq_sub variance_const_mul)

/-- Gaussian score moments with the actual full Schur coefficient. -/
theorem tangentScore_moments {α : ℝ} (hα : 0 < α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n) :
    let Q := fixedTangentAction n j α V
    let S := tangentScore n j α V A
    (∫ B, Real.exp (-Q B)*S B) = 0 ∧
      (∫ B, Real.exp (-Q B)*(S B)^2) =
        (α*coordinateMass A-2*generatedQuadratic n j α V A)*fixedTangentPartition n j α V := by
  intro Q S
  let L := noiseRows n j α V
  let b := retainedRows n j α V A
  let c := 4*fixedNoiseRate α j/Real.pi^2
  have hc : 0<c := by dsimp only [c]; positivity [fixedNoiseRate_pos hα j]
  have hcost (B : HistoryTangent n j) : ‖L B‖^2 = 2*Q B :=
    noiseRows_norm_sq hα.le n j V hV B
  have hL (B : HistoryTangent n j) : c*coordinateMass B ≤ ‖L B‖^2 := by
    have h := SU2WilsonAveragedGaussian.fixedTangentAction_lower hα n j V hV B
    rw [hcost B]
    dsimp only [Q,c]
    calc
      _ = 2*(2*fixedNoiseRate α j/Real.pi^2*coordinateMass B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  have h := gaussian_row_moments L b hc hL
  dsimp only at h
  have hQ (B : HistoryTangent n j) : -‖L B‖^2/2 = -Q B := by
    rw [hcost B]
    ring
  have hS (B : HistoryTangent n j) : S B = ⟪b,L B⟫_ℝ :=
    tangentScore_eq_row_inner hα.le n j V A B
  simp_rw [hQ,←hS] at h
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  change ‖retainedRows n j α V A‖^2 - eliminated L b = _
  rw [retainedRows_norm_sq hα.le]
  unfold generatedQuadratic coordinateMass
  dsimp only [L,b]
  ring

/-- The limit of the actual posterior variance of the retained score in
units of the starting inverse coupling. The leading term uses the full
flat-background Schur complement. -/
theorem tendsto_retainedScore_variance {α : ℝ} (hα : 0 < α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n) :
    Tendsto (fun t : ℝ => variance (fun u => t⁻¹*retainedScore n j α V A u)
      (fixedLaw n j ((t^2)⁻¹) α V)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (α*coordinateMass A-2*generatedQuadratic n j α V A)) := by
  let S := retainedScore n j α V A
  let μ (t : ℝ) := fixedLaw n j ((t^2)⁻¹) α V
  let v := α*coordinateMass A-2*generatedQuadratic n j α V A
  have hZ := fixedTangentPartition_pos hα n j V hV
  have hm := tangentScore_moments hα n j V hV A
  dsimp only at hm
  have h1 := tendsto_retainedScore_moment hα n j V hV A 1
  simp only [pow_one,hm.1,zero_div] at h1
  have h2 := tendsto_retainedScore_moment hα n j V hV A 2
  rw [hm.2,mul_div_cancel_right₀ _ hZ.ne'] at h2
  have h := h2.sub (h1.pow 2)
  simp only [zero_pow (by decide : 2≠0),sub_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  let F : C(NoiseConfig n j,ℝ) := ⟨fun u => t⁻¹*S u,S.continuous.const_mul t⁻¹⟩
  have hp : MemLp F 2 (μ t) :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  change _ = variance F (μ t)
  rw [variance_eq_sub hp]
  rfl

open StrongCouplingCrossing (Site step holonomy)
open SU2WilsonAveragedRelativeEntropy (coarsestField retainedSource historyCost_difference)
open SU2WilsonAveragedFixedRoot (fixedChart fixedRootMap relativeDensity_eq_fixedIntegral)
open SU2WilsonAveragedLaplace (historyCost relativeDensity generatedFreeEnergy)
open SU2WilsonAveragedKernel (pairing)
open SU2WilsonAveragedHessian (imaginary_star)
open SU2WilsonAveragedSmallFieldHessian (deriv2_ray)
open WilsonHaarSchurResponse (cost coarseRay score contact law freeEnergyRay)
open WilsonFlatKineticComparison (fieldEnergy fieldCurl gaugeGradient adjointAction_one leftVariation)

/-- Flat constant tangent directions can be physical. On the periodic
identity background a nonzero constant field is not an infinitesimal gauge
transformation. -/
theorem constant_ne_gaugeGradient (n : ℕ) {a : Vector} (ha : a ≠ 0)
    (φ : Site 4 n → ℍ) :
    (fun _ : Link 4 n => imaginary a) ≠ gaugeGradient (1 : Field n) φ := by
  intro h
  let μ : Fin 4 := 0
  have he (x : Site 4 n) : imaginary a = φ x-φ (x+step μ) := by
    have hx := congrFun h (x,μ)
    simpa only [gaugeGradient,Pi.one_apply,adjointAction_one] using hx
  have hs : (∑ x : Site 4 n, imaginary a) = ∑ x : Site 4 n, (φ x-φ (x+step μ)) :=
    Finset.sum_congr rfl (fun x _ => he x)
  have hperm : (∑ x : Site 4 n, φ (x+step μ)) = ∑ x, φ x :=
    Equiv.sum_comp (Equiv.addRight (step μ) : Site 4 n ≃ Site 4 n) φ
  rw [sum_sub_distrib,hperm,sub_self,sum_const,←Nat.cast_smul_eq_nsmul ℝ] at hs
  have hcard : (↑(Finset.univ : Finset (Site 4 n)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0,mem_univ _⟩).ne'
  have hzero := (smul_eq_zero.mp hs).resolve_left hcard
  exact ha (norm_eq_zero.mp (by rw [←SU2WilsonCoordinates.norm_imaginary,hzero,norm_zero]))

private lemma identity_flat (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n 1 = 0 := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply sum_eq_zero
  intro p _
  simp [holonomy, SU2WilsonBlockIntegration.potential, specialUnitaryWilsonPotential,
    Matrix.trace, Fin.sum_univ_two]

private theorem generatedQuadratic_identity_constant (n j : ℕ) (a : Vector) :
    generatedQuadratic n j 4 1 (fun _ => a) = 0 := by
  have he : fieldEnergy (1 : Field n) (fun _ => imaginary a)=0 := by
    simp [fieldEnergy,fieldCurl,adjointAction_one,add_sub_cancel_right]
  have h := WilsonReferenceTangentLift.generatedQuadratic_upper_curvature
    (1 : Field n) (identity_flat n) j (fun _ => a)
  rw [he,mul_zero] at h
  have hnonneg : 0≤generatedQuadratic n j 4 1 (fun _ => a) := by
    unfold generatedQuadratic eliminated
    positivity
  linarith only [h,hnonneg]

/-- At the frozen calibration there is an actual order-beta score variance
in a flat direction. This holds at every fixed finite volume and depth. -/
theorem tendsto_constantScore_variance (n j : ℕ) (a : Vector) :
    Tendsto (fun t : ℝ => variance (fun u => t⁻¹*retainedScore n j 4 1 (fun _ => a) u)
      (fixedLaw n j ((t^2)⁻¹) 4 1)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (4*coordinateMass (fun _ : Link 4 n => a))) := by
  simpa only [generatedQuadratic_identity_constant,mul_zero,sub_zero] using
    tendsto_retainedScore_variance (show (0:ℝ)<4 by norm_num) n j 1 (identity_flat n) (fun _ => a)

/-- No bound by an arbitrarily small fraction of beta times counting
mass can hold for the raw score, even at fixed volume and depth. -/
theorem eventually_constantScore_variance_gt (n j : ℕ) {a : Vector} (ha : a ≠ 0)
    {c : ℝ} (hc : c < 4) :
    ∀ᶠ t : ℝ in 𝓝[Ioi (0:ℝ)] 0,
      c*coordinateMass (fun _ : Link 4 n => a) <
        variance (fun u => t⁻¹*retainedScore n j 4 1 (fun _ => a) u)
          (fixedLaw n j ((t^2)⁻¹) 4 1) := by
  have hm : 0 < coordinateMass (fun _ : Link 4 n => a) := by
    unfold coordinateMass
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha))
      (single_le_sum (fun l _ => sq_nonneg ‖(fun _ : Link 4 n => a) l‖) (mem_univ (0,0)))
  exact (tendsto_constantScore_variance n j a).eventually
    (Ioi_mem_nhds (mul_lt_mul_of_pos_right hc hm))

/-- The unshifted contact divided by the starting inverse coupling. The
mean of the sixteen paths is left unnormalized. -/
def retainedContact (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n) :
    C(NoiseConfig n j,ℝ) :=
  ⟨fun u => ∑ l : Link 4 n, (α*‖A l‖^2)*⟪quaternion (V l),
      mean (rootedSection n V (fun i => u (coarsestIndex n j i))) l⟫_ℝ, by
    have hU : Continuous (fun u : NoiseConfig n j =>
        rootedSection n V (fun i => u (coarsestIndex n j i))) :=
      (continuous_rootedSection n V).comp (continuous_pi (fun i => continuous_apply (coarsestIndex n j i)))
    exact continuous_finsetSum _ (fun l _ =>
      (continuous_const.inner ((continuous_mean l).comp hU)).const_mul _)⟩

theorem retainedContact_one (n j : ℕ) (α : ℝ) (V : Field n) (A : CoarseTangent n) :
    retainedContact n j α V A 1 = α*coordinateMass A := by
  simp only [retainedContact,ContinuousMap.coe_mk,Pi.one_apply,
    show (fun _ : SU2WilsonAveragedRooted.RootIndex n => (1:SU2)) = 1 from rfl,
    SU2WilsonAveragedRooted.rootedSection_one,SU2WilsonAveragedRooted.mean_referenceLift,
    real_inner_self_eq_norm_sq,SU2WilsonCoordinates.norm_quaternion,one_pow,mul_one,
    coordinateMass,Finset.mul_sum]

private lemma imaginary_square (a : Vector) :
    imaginary a*imaginary a=-(‖a‖^2 : ℝ) • (1 : ℍ) := by
  have h := Quaternion.self_mul_star (imaginary a)
  rw [imaginary_star,mul_neg,Quaternion.normSq_eq_norm_mul_self,SU2WilsonCoordinates.norm_imaginary] at h
  rw [←Quaternion.coe_mul_eq_smul,mul_one,pow_two,Quaternion.coe_neg]
  simpa only [neg_neg] using congrArg Neg.neg h

private lemma unshifted_cost (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (B : HistoryTangent n j) (t : ℝ) :
    cost n j β α V A 0 (t,B)=historyCost n j β α (V,fixedChart n j V B)-
      retainedSource n j β α (coarseRay n V A t) V (fixedChart n j V B) := by
  have hz : WilsonHaarSchurResponse.shift n j (0 : HistoryTangent n j) t=1 := by
    funext i
    simp [WilsonHaarSchurResponse.shift]
  rw [cost,hz,one_mul,←fixedChart]
  change historyCost n j β α (coarseRay n V A t,fixedChart n j V B)=_
  linarith only [historyCost_difference n β α j (coarseRay n V A t) V (fixedChart n j V B)]

theorem contact_eq_retainedContact (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : CoarseTangent n) (B : HistoryTangent n j) :
    contact n j β α V A 0 B=β*retainedContact n j α V A (fun i => expChart (B i)) := by
  let H := fixedChart n j V B
  let M := mean (coarsestField n j H)
  let q (l : Link 4 n) (t : ℝ) := quaternion (expChart (t • A l))
  let X (l : Link 4 n) := imaginary (A l)
  let v (l : Link 4 n) := quaternion (V l)
  have hf (l : Link 4 n) (t : ℝ) : HasDerivAt (q l) (q l t*X l) t := by
    simpa only [q,X,SU2WilsonCoordinates.quaternion_expChart,map_smul] using
      hasDerivAt_exp_smul_const (imaginary (A l)) t
  have hd (t : ℝ) :
      HasDerivAt (fun t => cost n j β α V A 0 (t,B))
        (-(α*β)*∑ l, ⟪q l t*X l*v l,M l⟫_ℝ) t := by
    have hterm (l : Link 4 n) : HasDerivAt (fun t => ⟪q l t*v l,M l⟫_ℝ-⟪v l,M l⟫_ℝ)
        ⟪q l t*X l*v l,M l⟫_ℝ t := by
      simpa only [inner_zero_right,add_zero,zero_add] using
        (((hf l t).mul_const (v l)).inner ℝ (hasDerivAt_const t (M l))).sub_const _
    have hh := (HasDerivAt.sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n))) => hterm l)).const_mul (α*β)
    have h := (hasDerivAt_const t (historyCost n j β α (V,H))).sub hh
    have he : (fun t => cost n j β α V A 0 (t,B)) =
        (fun _ : ℝ => historyCost n j β α (V,H)) -
          (fun t => α*β*∑ l, (⟪q l t*v l,M l⟫_ℝ-⟪v l,M l⟫_ℝ)) := by
      funext t
      rw [unshifted_cost]
      simp only [Pi.sub_apply,retainedSource,ContinuousMap.coe_mk,pairing,coarseRay,leftVariation,
        SU2WilsonCoordinates.quaternion_mul,SU2WilsonCoordinates.vectorL_imaginary,q,v,M,H]
    rw [he]
    simpa only [Finset.sum_apply,zero_sub,neg_mul] using h
  have hterm (l : Link 4 n) : HasDerivAt (fun t => ⟪q l t*X l*v l,M l⟫_ℝ)
      (-‖A l‖^2*⟪v l,M l⟫_ℝ) 0 := by
    have h := ((((hf l 0).mul_const (X l)).mul_const (v l)).inner ℝ (hasDerivAt_const 0 (M l)))
    have he : q l 0*X l*X l*v l=(-‖A l‖^2) • v l := by
      simp only [q,zero_smul,expChart_zero,SU2WilsonCoordinates.quaternion_one,one_mul,X,
        imaginary_square,smul_mul_assoc]
    simpa only [he,inner_zero_right,zero_add,add_zero,real_inner_smul_left] using h
  have h := (HasDerivAt.sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n))) => hterm l)).const_mul (-(α*β))
  have hr : deriv (deriv (fun t => cost n j β α V A 0 (t,B))) 0 =
      -(α*β)*∑ l, -‖A l‖^2*⟪v l,M l⟫_ℝ := by
    rw [funext (fun t => (hd t).deriv)]
    simpa only [Finset.sum_apply] using h.deriv
  have he : (fun t : ℝ => cost n j β α V A 0 (((0:ℝ),B)+t • ((1:ℝ),0))) =
      (fun t => cost n j β α V A 0 (t,B)) := by
    funext t
    simp only [Prod.smul_mk,smul_eq_mul,mul_one,smul_zero,Prod.mk_add_mk,zero_add,add_zero]
  have hc := deriv2_ray (WilsonHaarSchurResponse.contDiff_cost n j β α V A 0)
    ((0:ℝ),B) ((1:ℝ),0) 0
  rw [he,hr,zero_smul,add_zero] at hc
  change _ = contact n j β α V A 0 B at hc
  rw [←hc]
  simp only [retainedContact,ContinuousMap.coe_mk,←coarsestL_apply]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [M,H,v]
  rw [WilsonBoundaryScoreForcing.coarsest_fixedChart]
  dsimp only [rootedChart]
  ring

theorem score_eq_retainedScore (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : CoarseTangent n) (B : HistoryTangent n j) :
    score n j β α V A 0 B=β*retainedScore n j α V A (fun i => expChart (B i)) := by
  rw [actual_score_eq,congrFun (retainedScore_chart n j α V A) B]
  simp only [Function.comp_apply,boundaryScore,linkScore,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The two presentations of the same full Haar posterior have identical
marked integrals, with their common generated normalization retained. -/
theorem integral_logHaar_eq_fixedLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (F : C(NoiseConfig n j,ℝ)) :
    (∫ B : HistoryTangent n j, F (fun i => expChart (B i)) ∂law n j β α V) =
      ∫ u, F u ∂fixedLaw n j β α V := by
  rw [WilsonHaarSchurResponse.integral_law,fixedLaw,
    integral_normalizedLaw volume _ (fixedWeight_pos n j β α V),expectation,
    relativeDensity_eq_fixedIntegral]
  congr 1
  let G : C(NoiseConfig n j,ℝ) := F*fixedWeight n j β α V
  have h := WilsonHaarSchurResponse.integral_pi_exp n j G G.continuous
  simpa only [G,ContinuousMap.mul_apply,SU2WilsonAveragedFixedRoot.fixedCost,
    fixedWeight,ContinuousMap.comp_apply,ContinuousMap.coe_mk, fixedChart,mul_comm] using h

/-- The corresponding exact full-law identity for the square fluctuation. -/
theorem variance_logHaar_eq_fixedLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (F : C(NoiseConfig n j,ℝ)) :
    variance (fun B : HistoryTangent n j => F (fun i => expChart (B i))) (law n j β α V) =
      variance F (fixedLaw n j β α V) := by
  let := WilsonHaarSchurResponse.law_probability n j β α V
  have hF : MemLp F 2 (fixedLaw n j β α V) :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  have hB : MemLp (fun B : HistoryTangent n j => F (fun i => expChart (B i))) 2
      (law n j β α V) :=
    WilsonHaarSchurResponse.law_memLp n j β α V _
      (F.continuous.comp (continuous_pi fun i =>
        SU2WilsonCoordinates.continuous_expChart.comp (continuous_apply i)))
  rw [variance_eq_sub hB,variance_eq_sub hF,integral_logHaar_eq_fixedLaw]
  congr 1
  simp only [Pi.pow_apply,pow_two]
  exact integral_logHaar_eq_fixedLaw n j β α V (F*F)

/-- Every bounded continuous group mark concentrates at the centered
configuration under the full rooted Haar posterior at a fixed flat background. -/
theorem tendsto_fixedLaw_integral {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (F : C(NoiseConfig n j,ℝ)) :
    Tendsto (fun t : ℝ => ∫ u, F u ∂fixedLaw n j ((t^2)⁻¹) α V)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (F 1)) := by
  let Q := fixedTangentAction n j α V
  let W (β : ℝ) := fixedWeight n j β α V
  have hW (β : ℝ) (hβ : 0<β) (u : NoiseConfig n j) :
      ‖W β u‖ ≤ Real.exp (-β*fixedNoiseRate α j*SU2HaarLaplace.coordinatePotential u) := by
    exact fixedWeight_potential_bound hα hβ n j V u
  have hT (B : HistoryTangent n j) :
      Tendsto (fun t : ℝ => F (fun i => expChart (t • B i))) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (F 1)) := by
    have hc : Continuous (fun t : ℝ => F (fun i => expChart (t • B i))) := by
      exact F.continuous.comp (continuous_pi fun i =>
        SU2WilsonCoordinates.continuous_expChart.comp (continuous_id.smul continuous_const))
    have h := (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have he : (fun i : NoiseIndex n j => expChart ((0:ℝ) • B i)) = 1 := by
      funext i
      simp only [zero_smul,expChart_zero,Pi.one_apply]
    simpa only [he] using h
  have h := tendsto_normalized_scaled_mark W (fun _ => F)
    (fixedNoiseRate_pos hα j) (norm_nonneg F) 0 hW Q (fun _ => F 1)
    (fixedTangentPartition_pos hα n j V hV)
    (fun B => (tendsto_fixedCost_tangent hα n j V hV B).neg.rexp) hT
    (fun t ht B hB => by simpa only [pow_zero,mul_one] using F.norm_coe_le_norm _)
  have hZ : 0 < ∫ B, Real.exp (-Q B) := fixedTangentPartition_pos hα n j V hV
  have hlim : (∫B, Real.exp (-Q B)*F 1)/(∫B, Real.exp (-Q B))=F 1 := by
    rw [integral_mul_const, mul_comm, mul_div_cancel_right₀ _ hZ.ne']
  rw [hlim] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change expectation volume (W ((t^2)⁻¹)) F = ∫ u, F u ∂fixedLaw n j ((t^2)⁻¹) α V
  exact (integral_normalizedLaw volume _ (fixedWeight_pos n j ((t^2)⁻¹) α V) F).symm

open _root_.ProbabilityTheory (covariance_self)

/-- The exact unshifted, signed response divided by beta converges to
twice the full flat Schur cost. All older densities and intermediate
normalizers are retained at every beta along the limit. -/
theorem tendsto_generatedCurvature {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n) :
    Tendsto (fun t : ℝ => t^2*deriv (deriv (fun x =>
      generatedFreeEnergy n j ((t^2)⁻¹) α (coarseRay n V A x))) 0)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (2*generatedQuadratic n j α V A)) := by
  let C := retainedContact n j α V A
  let S := retainedScore n j α V A
  have hC := tendsto_fixedLaw_integral hα n j V hV C
  rw [show C 1 = α*coordinateMass A from retainedContact_one n j α V A] at hC
  have h := hC.sub (tendsto_retainedScore_variance hα n j V hV A)
  rw [show α*coordinateMass A-(α*coordinateMass A-2*generatedQuadratic n j α V A)=
    2*generatedQuadratic n j α V A by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  let β := (t^2)⁻¹
  have htβ : t^2*β=1 := mul_inv_cancel₀ (pow_ne_zero _ ht.ne')
  have htβ' : t*β=t⁻¹ := by dsimp only [β];field_simp
  have hray : freeEnergyRay n j β α V A=(fun x =>
      generatedFreeEnergy n j β α (coarseRay n V A x)-Real.log (relativeDensity n j β α 1)) :=
    funext (WilsonHaarSchurResponse.freeEnergyRay_eq_generated n j β α V A)
  have hsign := WilsonHaarSchurResponse.deriv2_actual n j β α V A 0
  rw [hray,deriv_sub_const_fun,covariance_self
    (WilsonHaarSchurResponse.score_continuous n j β α V A 0).aemeasurable] at hsign
  change (∫u, C u ∂fixedLaw n j β α V)-
      variance (fun u => t⁻¹*S u) (fixedLaw n j β α V) = _
  rw [hsign,mul_sub]
  congr 1
  · simp_rw [contact_eq_retainedContact]
    rw [integral_const_mul,←mul_assoc,htβ,one_mul,integral_logHaar_eq_fixedLaw]
  · rw [←variance_const_mul]
    simp_rw [score_eq_retainedScore,←mul_assoc,htβ']
    exact (variance_logHaar_eq_fixedLaw n j β α V
      ⟨fun u => t⁻¹*S u,S.continuous.const_mul t⁻¹⟩).symm

/-- The entire order-beta contact and variance cancel in a constant
flat direction of the actual generated prior. -/
theorem tendsto_constantCurvature (n j : ℕ) (a : Vector) :
    Tendsto (fun t : ℝ => t^2*deriv (deriv (fun x =>
      generatedFreeEnergy n j ((t^2)⁻¹) 4 (coarseRay n 1 (fun _ => a) x))) 0)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
  simpa only [generatedQuadratic_identity_constant,mul_zero] using
    tendsto_generatedCurvature (show (0:ℝ)<4 by norm_num) n j 1 (identity_flat n) (fun _ => a)

end Mettapedia.QuantumTheory.YangMills.WilsonFlatPriorResponse
