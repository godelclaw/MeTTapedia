/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness
import Mettapedia.QuantumTheory.YangMills.SU2FlatGauge
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCoherence
import Mettapedia.QuantumTheory.YangMills.WilsonReverseGuardedSource
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedCurrentKinetic
import Mettapedia.ProbabilityTheory.FiniteRangeChebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A sharper precision bound for three averaged Wilson kernels

Intermediate curvature jets are controlled by the same finest jet and the
actual mismatch jets. Combining this with the independent-root mass estimate
improves the joint quadratic bound needed for a supported inverse.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Finset Filter
open scoped Classical Topology Quaternion ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonShortHistoryPrecision

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarQuadratic
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarFrames SU2WilsonAveragedCartanJets
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedLaplace
open SU2WilsonAveragedEntropy SU2WilsonAveragedNormalizer
open MaxwellAveragedBackground (energy)
open MaxwellAveragedBackgroundSoft (mass)

private lemma tendsto_cartan_wilson (n : ℕ) (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖ = 1)
    (A : Link 4 n → ℂ) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ * SU2WilsonAssembly.ScaleTwo.totalAction n
        (SU2WilsonAveragedFlat.variation u hu A t)) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (energy (fun μ => (u μ)^2) A / 2)) := by
  let U := SU2WilsonAveragedFlat.variation u hu A
  let f := fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (U t)
  have hU (e : Link 4 n) : ContDiff ℝ 2 (fun t => quaternion (U t e)) := by
    simp only [U, SU2WilsonAveragedFlat.variation, quaternion_mul]
    exact (SU2WilsonAveragedHessian.contDiff_expChart _).mul contDiff_const
  have hf : ContDiffAt ℝ 2 f 0 := by
    simp only [f, SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact (ContDiff.sum (fun p _ => SU2WilsonAveragedHessian.contDiff_potential _
      (contDiff_holonomy_curve U hU p))).contDiffAt
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [show U 0 = cartanFamily n (fun _ => u) (fun _ => hu) 0 from
      by
        funext e
        apply quaternion_injective
        simpa only [U, cartanFamily, SU2WilsonAveragedFlat.quaternion_cartan] using
          SU2WilsonAveragedFlat.variation_zero u hu A e]
    exact cartanFamily_flat n (fun _ => u) (fun _ => hu) 0
  have hmin : IsLocalMin f 0 := by
    filter_upwards [] with t
    rw [hf0]
    exact SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n (U t)
  have h₂ := (wilson_hessian_of_flat_curve U hU hf0).deriv
  have he : (∑ p : Plaquette 4 n,
      ‖deriv (fun t => quaternion (holonomy (fun i => U t (linkAt p i)))) 0‖^2) =
        energy (fun μ => (u μ)^2) A := by
    unfold MaxwellAveragedBackground.energy
    apply sum_congr rfl
    intro p _
    rw [(SU2WilsonAveragedFlat.hasDerivAt_holonomy u hu U A
      (SU2WilsonAveragedFlat.variation_zero _ _ _)
      (SU2WilsonAveragedFlat.hasDerivAt_variation _ _ _) p).deriv,
      SU2WilsonAveragedFlat.norm_charged]
  change deriv (deriv f) 0 = _ at h₂
  simpa only [h₂, he] using SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hf hf0
    hmin.deriv_eq_zero

private lemma intermediate_curvature_three_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀ k μ, ‖u k μ‖ = 1) (hu2 : ∀ k μ, (u (k+1) μ)^2 = u k μ)
    (a : NoiseIndex n 2 → ℂ) :
    energy (fun μ => (u 1 μ)^2) (finestAmplitude n 0 (fun i => a (.inl (.inl i)))) +
        energy (fun μ => (u 2 μ)^2) (finestAmplitude n 1 (fun i => a (.inl i))) ≤
      36 * chargedTangentAction n 2 4 u a := by
  let ζ (k : ℕ) (μ : Fin 4) := (u k μ)^2
  let A₁ := finestAmplitude n 0 (fun i => a (.inl (.inl i)))
  let A₂ := finestAmplitude n 1 (fun i => a (.inl i))
  let A₃ := finestAmplitude n 2 a
  have hz (k : ℕ) (μ : Fin 4) : ‖ζ k μ‖ = 1 := by simp [ζ, hu]
  have hs (k : ℕ) (μ : Fin 4) : ζ k μ = (ζ (k+1) μ)^2 := by simp [ζ, hu2]
  have h₁ := MaxwellAveragedBackgroundSoft.uniform_history_coercivity
    (α := 4) (by norm_num) (fun k => ζ (k+1)) (fun k => hz (k+1))
    (fun k => hs (k+1)) (doubleIndex n) 2 (A₃, A₂, A₁)
  have h₂ := MaxwellAveragedBackgroundSoft.uniform_history_coercivity
    (α := 4) (by norm_num) (fun k => ζ (k+2)) (fun k => hz (k+2))
    (fun k => hs (k+2)) (scaleIndex n 2) 1 (A₃, A₂)
  let E := energy (ζ 3) A₃
  let P₃ := mass (A₂ - MaxwellAveragedBackground.block (ζ 3) A₃)
  let P₂ := mass (A₁ - MaxwellAveragedBackground.block (ζ 2) A₂)
  let P₁ := mass ((0 : Link 4 n → ℂ) - MaxwellAveragedBackground.block (n := n) (ζ 1) A₁)
  change MaxwellAveragedSoft.softRate 4 * energy (ζ 1) A₁ ≤ E + 4*(0 + P₂ + P₃) at h₁
  change MaxwellAveragedSoft.softRate 4 * energy (ζ 2) A₂ ≤ E + 4*(0 + P₃) at h₂
  have hp : chargedPenalty n u 2 a = P₃ + P₂ + P₁ := by
    simp only [chargedPenalty, chargedMismatch_eq_unanchored n _ u hu, parentAmplitude]
    change P₃ + (P₂ + P₁) = P₃ + P₂ + P₁
    exact (add_assoc _ _ _).symm
  have hP₁ : 0 ≤ P₁ := MaxwellAveragedBackgroundSoft.mass_nonneg _
  have hP₂ : 0 ≤ P₂ := MaxwellAveragedBackgroundSoft.mass_nonneg _
  have hs4 : MaxwellAveragedSoft.softRate 4 = 1/9 := by norm_num [MaxwellAveragedSoft.softRate]
  rw [hs4] at h₁ h₂
  change energy (ζ 1) A₁ + energy (ζ 2) A₂ ≤ _
  unfold chargedTangentAction
  rw [hp]
  change _ ≤ 36 * (1/2 * (E + 4*(P₃ + P₂ + P₁)))
  linarith

/-- The joint Cartan Hessian for three kernels keeps all soft mismatches and
has an explicit counting-mass lower bound before volume and holonomies. -/
theorem charged_three_tangent_lower (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀ k μ, (b (k+1) μ)^2 = b k μ) (a : NoiseIndex n 2 → ℂ) :
    (1 / 4000000000 : ℝ) * (∑ i, ‖a i‖^2) ≤
      2 * chargedTangentAction n 2 4 (fun k μ => (b k μ : ℂ)) a := by
  let u (k : ℕ) (μ : Fin 4) := (b k μ : ℂ)
  have hu (k : ℕ) (μ : Fin 4) : ‖u k μ‖ = 1 := (b k μ).norm_coe
  have hu2 (k : ℕ) (μ : Fin 4) : (u (k+1) μ)^2 = u k μ := by
    simpa only [Circle.coe_pow] using congrArg (fun z : Circle => (z : ℂ)) (hb k μ)
  let B := cartanFamily n u hu
  let G := matchingFrames n B
  let A := chargedNoise n 2 a
  let A' := rotateTangent n G 2 A
  let X := chargedTangentAction n 2 4 u a
  let h (t : ℝ) := freeRay n 2 B A t
  let F (t : ℝ) := fixedChartAction n 2 4 (B 0) (t • A')
  let C₁ (t : ℝ) := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (h t).2.2
  let C₂ (t : ℝ) := SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n 2) (h t).2.1
  have hframe := matchingFrames_reference n B (cartanFamily_flat n u hu)
    (cartanFamily_block n u hu hu2)
  have hg (t : ℝ) : historyGaugeAct n G 2 (fixedChart n 2 (B 0) (t • A')) = h t := by
    have he := gauge_fixedRootMap_conjugate n B G hframe 2 (fun i => expChart (t • A i))
    rw [conjugateNoises_exp] at he
    exact he
  have hg₀ : WilsonDyadicGeometry.gaugeAct (G 0) (B 0) = B 0 := by
    change WilsonDyadicGeometry.gaugeAct (1 : Site 4 n → SU2) (B 0) = B 0
    exact gaugeAct_one _
  have hcost (t : ℝ) : historyAction n 2 4 (B 0, h t) = F t := by
    have he := historyAction_gauge n 2 G (matchingFrames_double n B) 4 (B 0)
      (fixedChart n 2 (B 0) (t • A'))
    rw [hg₀, hg] at he
    exact he
  have hcurv (t : ℝ) : historyCurvatureSum n 2 (fixedChart n 2 (B 0) (t • A')) =
      historyCurvatureSum n 2 (h t) := by
    rw [← hg]
    simp only [historyGaugeAct, historyCurvatureSum,
      SU2WilsonAssembly.ScaleTwo.totalAction_gauge]
  have hpen (t : ℝ) : historyPenalty n 2 (B 0, fixedChart n 2 (B 0) (t • A')) =
      historyPenalty n 2 (B 0, h t) := by
    have he := historyPenalty_gauge n G (matchingFrames_double n B) 2 (B 0)
      (fixedChart n 2 (B 0) (t • A'))
    rw [hg₀, hg] at he
    exact he.symm
  have hsum (t : ℝ) : historyCurvatureSum n 2 (h t) + 4 * historyPenalty n 2 (B 0, h t) =
      F t + C₁ t + C₂ t := by
    rw [← hcost]
    simp only [historyCurvatureSum, historyAction, ContinuousMap.coe_mk, finestField, C₁, C₂]
    ring
  have hlimF : Tendsto (fun t => (t^2)⁻¹ * F t) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 X) := by
    have hlim := tendsto_fixedClassical_tangent (α := 4) (by norm_num) n 2 (B 0)
      (cartanFamily_flat n u hu 0) A'
    have he : fixedTangentAction n 2 4 (B 0) A' = X := freeTangentAction_charged n 2 4 u hu hu2 a
    simpa only [F, he] using hlim
  have hlim₁ : Tendsto (fun t => (t^2)⁻¹ * C₁ t) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (energy (fun μ => (u 1 μ)^2) (finestAmplitude n 0 (fun i => a (.inl (.inl i)))) / 2)) := by
    have he (t : ℝ) : (h t).2.2 = SU2WilsonAveragedFlat.variation (u 1) (hu 1)
        (finestAmplitude n 0 (fun i => a (.inl (.inl i)))) t :=
      congrFun (finest_chargedRay n 0 u hu (fun i => a (.inl (.inl i)))) t
    simp only [C₁, he]
    exact tendsto_cartan_wilson (scaleIndex n 1) (u 1) (hu 1) _
  have hlim₂ : Tendsto (fun t => (t^2)⁻¹ * C₂ t) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (energy (fun μ => (u 2 μ)^2) (finestAmplitude n 1 (fun i => a (.inl i))) / 2)) := by
    have he (t : ℝ) : (h t).2.1 = SU2WilsonAveragedFlat.variation (u 2) (hu 2)
        (finestAmplitude n 1 (fun i => a (.inl i))) t :=
      congrFun (finest_chargedRay n 1 u hu (fun i => a (.inl i))) t
    simp only [C₂, he]
    exact tendsto_cartan_wilson (scaleIndex n 2) (u 2) (hu 2) _
  have hlim := ((hlimF.add hlim₁).add hlim₂).const_mul (fixedNoiseFactor 4 2)
  have hM : SU2HaarLaplace.coordinateMass A' = ∑ i, ‖a i‖^2 := by
    rw [SU2WilsonAveragedGaussian.coordinateMass_rotate]
    exact SU2WilsonAveragedGaussian.coordinateMass_charged n 2 a
  have hbound : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (2 / Real.pi^2) * (∑ i, ‖a i‖^2) ≤
        fixedNoiseFactor 4 2 * ((t^2)⁻¹ * F t + (t^2)⁻¹ * C₁ t + (t^2)⁻¹ * C₂ t) := by
    filter_upwards [self_mem_nhdsWithin, (SU2HaarLaplace.logDomain_smul_eventually A').filter_mono
      nhdsWithin_le_nhds] with t ht hdom
    change 0 < t at ht
    have hl := SU2HaarLaplace.coordinatePotential_expChart_lower hdom
    rw [SU2HaarLaplace.coordinateMass_smul, hM] at hl
    have hd := fixed_noise_le_steps (α := 4) (by norm_num) n 2 (B 0)
      (fun i => expChart ((t • A') i))
    change SU2HaarLaplace.coordinatePotential (fun i => expChart ((t • A') i)) ≤
      fixedNoiseFactor 4 2 * (historyCurvatureSum n 2 (fixedChart n 2 (B 0) (t • A')) +
        4 * historyPenalty n 2 (B 0, fixedChart n 2 (B 0) (t • A'))) at hd
    rw [hcurv, hpen, hsum] at hd
    have hs := mul_le_mul_of_nonneg_left (hl.trans hd) (inv_nonneg.mpr (sq_nonneg t))
    rw [show (t^2)⁻¹ * (2 / Real.pi^2 * (t^2 * ∑ i, ‖a i‖^2)) =
        2 / Real.pi^2 * ∑ i, ‖a i‖^2 by field_simp [ht.ne'],
      show (t^2)⁻¹ * (fixedNoiseFactor 4 2 * (F t + C₁ t + C₂ t)) =
        fixedNoiseFactor 4 2 * ((t^2)⁻¹ * F t + (t^2)⁻¹ * C₁ t + (t^2)⁻¹ * C₂ t) by ring] at hs
    exact hs
  have hl := ge_of_tendsto hlim hbound
  have hc := intermediate_curvature_three_le n u hu hu2 a
  have hF : fixedNoiseFactor 4 2 = 37884432 := by norm_num [fixedNoiseFactor]
  rw [hF] at hl
  have hπ : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hMpos : 0 ≤ ∑ i, ‖a i‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hratio : (1/8 : ℝ) ≤ 2 / Real.pi^2 :=
    (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)
  have hlow := mul_le_mul_of_nonneg_right hratio hMpos
  change _ ≤ 2 * X
  change _ ≤ 36 * X at hc
  linarith

private def neutralToCharged : SU2 :=
  SU2WilsonAveragedCoherence.unitOfNormSq ⟨1/2, 1/2, 1/2, 1/2⟩
    (by norm_num [Quaternion.normSq_def'])

private lemma adjoint_neutralToCharged (r : ℝ) :
    adjointEquiv neutralToCharged (neutralVector r) =
      SU2WilsonAveragedFlat.chargedVector (r : ℂ) := by
  have he := congrArg vectorL (imaginary_adjointEquiv neutralToCharged (neutralVector r))
  rw [vectorL_imaginary] at he
  refine he.trans ?_
  have hq : quaternion neutralToCharged = ⟨1/2, 1/2, 1/2, 1/2⟩ :=
    SU2WilsonAveragedCoherence.quaternion_unitOfNormSq _ _
  rw [SU2WilsonAveragedKernel.frame_apply, SU2WilsonAveragedLinearization.quaternion_inv_star, hq]
  ext i
  fin_cases i
  all_goals simp [vectorL, imaginary, neutralVector, SU2WilsonAveragedFlat.chargedVector]
  all_goals ring

private lemma neutral_three_tangent_lower (n : ℕ) (a : NoiseIndex n 2 → ℝ) :
    (1 / 4000000000 : ℝ) * (∑ i, (a i)^2) ≤
      2 * freeTangentAction n 2 4 (fun k => (1 : Field (scaleIndex n k))) (neutralNoise n 2 a) := by
  let b : ℕ → Fin 4 → Circle := fun _ _ => 1
  have hb (k : ℕ) (μ : Fin 4) : (b (k+1) μ)^2 = b k μ := by simp [b]
  have h := charged_three_tangent_lower n b hb (fun i => (a i : ℂ))
  have hc (k : ℕ) (μ : Fin 4) : ((b (k+1) μ : ℂ))^2 = (b k μ : ℂ) := by simp [b]
  have he : (2 * freeTangentAction n 2 4 (fun k => (1 : Field (scaleIndex n k)))
      (chargedNoise n 2 (fun i => (a i : ℂ)))) =
      2 * chargedTangentAction n 2 4 (fun k μ => (b k μ : ℂ)) (fun i => (a i : ℂ)) := by
    rw [← circleFamily_one n]
    exact congrArg (fun x : ℝ => 2*x) (freeTangentAction_charged n 2 4 _
      (fun k μ => (b k μ).norm_coe) hc _)
  have hblock := circleFamily_block n b hb
  change ∀ k, blockField (circleFamily n (fun _ _ => 1) (k+1)) =
      circleFamily n (fun _ _ => 1) k at hblock
  rw [circleFamily_one] at hblock
  have hg := freeTangentAction_adjoint n 2 4 (fun k => (1 : Field (scaleIndex n k)))
    (fun k => SU2WilsonAveragedLimit.action_one (scaleIndex n k))
    hblock neutralToCharged
    (fun k => by ext l; simp [WilsonDyadicGeometry.gaugeAct]) (neutralNoise n 2 a)
  have hg' : (fun i => adjointEquiv neutralToCharged (neutralNoise n 2 a i)) =
      chargedNoise n 2 (fun i => (a i : ℂ)) := by
    funext i
    exact adjoint_neutralToCharged (a i)
  rw [hg'] at hg
  rw [← hg, he]
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private lemma free_three_tangent_lower (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀ k μ, (b (k+1) μ)^2 = b k μ) (A : HistoryTangent n 2) :
    (1 / 4000000000 : ℝ) * SU2HaarLaplace.coordinateMass A ≤
      2 * freeTangentAction n 2 4 (circleFamily n b) A := by
  let a (i : NoiseIndex n 2) := (colorEquiv (A i)).1
  let z (i : NoiseIndex n 2) := (colorEquiv (A i)).2
  have hA : A = fun i => joinColor (a i) (z i) := by
    funext i
    exact ((colorEquiv_symm (colorEquiv (A i))).symm.trans
      (colorEquiv.symm_apply_apply (A i))).symm
  have hM : SU2HaarLaplace.coordinateMass A = (∑ i, (a i)^2) + ∑ i, ‖z i‖^2 := by
    unfold SU2HaarLaplace.coordinateMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [congrFun hA i, EuclideanSpace.real_norm_sq_eq, Complex.sq_norm]
    simp only [joinColor, WithLp.ofLp_toLp, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Complex.normSq_apply]
    change (z i).im^2 + (z i).re^2 + (a i)^2 = _
    ring
  have h₁ := neutral_three_tangent_lower n a
  have h₂ := charged_three_tangent_lower n b hb z
  have hE := freeTangentAction_color_decomposition n 2 4 b hb a z
  have hA' : A = neutralNoise n 2 a + chargedNoise n 2 z := hA.trans (joinColor_noise n 2 a z)
  rw [hM, hA', hE]
  change _ ≤ 2 * (_ + chargedTangentAction n 2 4 (fun k μ => (b k μ : ℂ)) z)
  linarith only [h₁, h₂]

private def extendHistoryFrame (n : ℕ) (B : ∀ k, Field (scaleIndex n k))
    (g : Site 4 n → SU2) : (k : ℕ) → Site 4 (scaleIndex n k) → SU2
  | 0 => g
  | k+1 => extendFrame (B (k+1)) (extendHistoryFrame n B g k)

private lemma gauge_fixedRootMap_to_history (n : ℕ) (V : Field n)
    (B : ∀ k, Field (scaleIndex n k)) (G : ∀ k, Site 4 (scaleIndex n k) → SU2)
    (hframe : ∀ k, WilsonDyadicGeometry.gaugeAct (G k) (referenceFamily n V k) = B k) :
    ∀ j (u : NoiseConfig n j),
      historyGaugeAct n G j (fixedRootMap n j V (conjugateNoises n G j u)) =
        freeHistory n B j u := by
  intro j
  induction j with
  | zero =>
    intro u
    change WilsonDyadicGeometry.gaugeAct (G 1) (SU2WilsonAveragedRooted.rootedSection n V
      (conjugateRootNoise n (G 1) u)) = _
    erw [gauge_rootedSection_conjugate]
    exact congrArg (fun R => extendNoise n u * R) (hframe 1)
  | succ j ih =>
    intro u
    change (WilsonDyadicGeometry.gaugeAct (G (j+2))
      (SU2WilsonAveragedRooted.rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1))
        (conjugateRootNoise (scaleIndex n (j+1)) (G (j+2)) (fun i => u (.inr i)))),
      historyGaugeAct n G j (fixedRootMap n j V (conjugateNoises n G j (fun i => u (.inl i))))) = _
    rw [gauge_rootedSection_conjugate, ih]
    exact Prod.ext (congrArg (fun R => extendNoise (scaleIndex n (j+1)) (fun i => u (.inr i)) * R)
      (hframe (j+2))) rfl

/-- Before volume, flat holonomy and all three-color rooted directions,
the exact joint classical Hessian of the width-four averaged history
has counting-mass reserve `1/4000000000` through three kernels. -/
theorem fixed_three_tangent_lower (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) (A : HistoryTangent n 2) :
    (1 / 4000000000 : ℝ) * SU2HaarLaplace.coordinateMass A ≤ 2 * fixedTangentAction n 2 4 V A := by
  obtain ⟨g, θ, _, hg⟩ := SU2FlatGauge.exists_gauge_cartan_of_zero_action n V hV
  let b := circleRoots θ
  let B := circleFamily n b
  let G := extendHistoryFrame n B g
  have hG (k : ℕ) (x : Site 4 (scaleIndex n k)) : G (k+1) (doubleSite x) = G k x :=
    extendFrame_double _ _ _
  have hb (k : ℕ) (μ : Fin 4) : (b (k+1) μ)^2 = b k μ := circleRoots_square θ k μ
  have hblock := circleFamily_block n b hb
  have hframe : ∀ k, WilsonDyadicGeometry.gaugeAct (G k) (referenceFamily n V k) = B k := by
    intro k
    induction k with
    | zero =>
      change WilsonDyadicGeometry.gaugeAct g V = circleFamily n b 0
      rw [hg]
      funext e
      change cartanHom (Circle.exp (θ e.2)) = cartanHom (Circle.exp (θ e.2 / (2:ℝ)^0))
      simp
    | succ k ih =>
      exact extendFrame_referenceLift _ _ (circleFamily_flat n b (k+1)) _ (ih.trans (hblock k).symm)
  let A₀ : HistoryTangent n 2 := fun i => ((adjointEquiv ((noiseFrames n G 2 i)⁻¹)).symm) (A i)
  have hA₀ : rotateTangent n G 2 A₀ = A := by
    funext i
    exact (adjointEquiv ((noiseFrames n G 2 i)⁻¹)).apply_symm_apply _
  have hM : SU2HaarLaplace.coordinateMass A₀ = SU2HaarLaplace.coordinateMass A := by
    rw [← SU2WilsonAveragedGaussian.coordinateMass_rotate n 2 G A₀, hA₀]
  have hE : (fun t : ℝ => historyAction n 2 4 (B 0, freeRay n 2 B A₀ t)) =
      fun t : ℝ => fixedChartAction n 2 4 V (t • A) := by
    funext t
    have hc := historyAction_gauge n 2 G hG 4 V (fixedChart n 2 V (t • A))
    have hr := gauge_fixedRootMap_to_history n V B G hframe 2 (fun i => expChart (t • A₀ i))
    rw [conjugateNoises_exp, hA₀] at hr
    have h0 : WilsonDyadicGeometry.gaugeAct (G 0) V = B 0 := hframe 0
    have hR : historyGaugeAct n G 2 (fixedChart n 2 V (t • A)) = freeRay n 2 B A₀ t := hr
    rw [h0, hR] at hc
    exact hc
  have h := free_three_tangent_lower n b hb A₀
  rw [hM, freeTangentAction_eq_deriv2 n 2 4 B (circleFamily_flat n b) hblock, hE] at h
  exact h

/-- The classical Hessian pays a current-coordinate reserve and a
separate joint mass debit at the same flat retained field. -/
theorem fixed_three_tangent_current_lower (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) (A : HistoryTangent n 2) :
    2 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 *
        SU2HaarLaplace.coordinateMass (WilsonBoundaryScoreForcing.coarsestL n 2 A) +
      (1 / 8000000000 : ℝ) * SU2HaarLaplace.coordinateMass A ≤
        2 * fixedTangentAction n 2 4 V A := by
  have hm := fixed_three_tangent_lower n V hV A
  have hc := WilsonCurvedCurrentKinetic.currentRate_mass_le_flat_gram n 2 le_rfl V hV A
  have hg := WilsonCurvedHistoryHessian.action_second n 2 4 V A
  rw [WilsonCurvedHistoryHessian.contact_eq_zero n 2 V hV A, add_zero] at hg
  rw [← hg] at hc
  change 4 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 *
    SU2HaarLaplace.coordinateMass (WilsonBoundaryScoreForcing.coarsestL n 2 A) ≤ _ at hc
  unfold fixedTangentAction at hm ⊢
  linarith only [hm, hc]

open Mettapedia.Analysis
open WilsonGaussianSourceLocality (frozenSpatialRate)
open WilsonKineticReference (factorDecayRate factorRadius wilsonReserve)
open SU2WilsonAveragedGaussianAnalytic (precisionRadius referenceRadius diagonalRadius
  diagonalMajorant gaugeMajorant regularMajorant)

/-- The definition of the frozen rate is kept. This upper bound pays the
whole declared halo of a finite-range inverse polynomial. -/
theorem frozenSpatialRate_upper : frozenSpatialRate ≤ 15 / (10 : ℝ)^41 := by
  have hq : (32 / 25 : ℝ) ≤ Real.exp (1/4) := by
    by_contra! h
    have h₁ := pow_lt_pow_left₀ h (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (1/4 : ℝ) = 1 by norm_num] at h₁
    linarith only [h₁, Real.exp_one_gt_d9]
  have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32/25) hq 5
  have h10 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32/25) hq 10
  rw [← Real.exp_nat_mul, show (5 : ℕ) * (1/4 : ℝ) = 5/4 by norm_num] at h5
  have hD : (115 : ℝ) ≤ diagonalMajorant := by
    unfold diagonalMajorant regularMajorant
    linarith only [h5, h10, hq]
  have hG : (55500000000 : ℝ) ≤ gaugeMajorant := by
    unfold gaugeMajorant regularMajorant
    linarith only [h5, hq]
  let D : ℝ := (1/1024) * (1/4) / (8*115)
  let P : ℝ := (1/132) * D / (8*55500000000)
  have hD' : referenceRadius ≤ D := by
    refine (min_le_right _ _ : referenceRadius ≤ diagonalRadius).trans ?_
    unfold diagonalRadius HolomorphicDiskBounds.nonzeroRadius
    refine (min_le_right _ _).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hD (by norm_num))
  have hP : precisionRadius ≤ P := by
    unfold precisionRadius HolomorphicDiskBounds.nonzeroRadius
    refine (min_le_right _ _).trans ?_
    calc
      _ ≤ ((1/132) * D) / (8*gaugeMajorant) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD' (by norm_num)) (by positivity)
      _ ≤ P := div_le_div_of_nonneg_left (by norm_num [D]) (by norm_num)
        (mul_le_mul_of_nonneg_left hG (by norm_num))
  have hF : factorRadius ≤ (1/557568) * P / (8*1107296256) := by
    unfold factorRadius PositiveFourierFactor.radius HolomorphicDiskBounds.nonzeroRadius wilsonReserve
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (by norm_num)) (by norm_num))
  have hR : factorDecayRate ≤ ((1/557568) * P / (8*1107296256)) / 6 := by
    unfold factorDecayRate
    calc
      _ ≤ ((1/557568) * P / (8*1107296256)) / (2*Real.pi) :=
        div_le_div_of_nonneg_right hF (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num [P, D]) (by norm_num)
        (by linarith only [Real.pi_gt_three])
  unfold frozenSpatialRate
  refine (div_le_div_of_nonneg_right ((min_le_left _ _).trans hR) (by norm_num)).trans ?_
  norm_num [P, D]

/-- Numerical inputs for the degree-`10^8` inverse polynomial. The
first inequality includes the exponential support-size weight in four
spatial dimensions. The second counts the rooted matrix endpoints. -/
theorem supported_polynomial_budget :
    let J : ℝ := (8*10^8+129)^4
    8*frozenSpatialRate*50000*J < 25 ∧
      2*13377*J < Real.exp 93 ∧
      (69 / (10 : ℝ)^8)^2 < 1/(8000000000*256 : ℝ) ∧
      (2*8000000000*13377*J * Real.exp 25) * (4/3) < (10 : ℝ)^62 := by
  intro J
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · calc
      _ ≤ 8*(15 / (10 : ℝ)^41)*50000*J := by gcongr; exact frozenSpatialRate_upper
      _ < _ := by norm_num [J]
  · have h : (27/10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    calc
      _ < (27/10 : ℝ)^93 := by norm_num [J]
      _ ≤ Real.exp 1 ^ 93 := pow_le_pow_left₀ (by norm_num) h _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  · have h : Real.exp 25 ≤ (3 : ℝ)^25 := by
      rw [show (25 : ℝ) = (25 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    calc
      _ ≤ (2*8000000000*13377*J * (3 : ℝ)^25) * (4/3) := by gcongr
      _ < _ := by norm_num [J]

section SupportedInverse

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
open Mettapedia.ProbabilityTheory.FiniteRangeChebyshev
  (residual inversePolynomial norm_residual_aeval_le norm_inversePolynomial_aeval_le
    inv_eq_polynomial_mul_tsum)
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination (quadratic posDef_of_lower)
open Mettapedia.ProbabilityTheory.MaskedPrecision (pad pad_isHermitian pad_bounds_on_support)

/-- The degree and rates used for the short precision give an exact
geometric inverse of the padded free block. The form bounds concern
only vectors supported on the free mask. -/
theorem supported_short_polynomial_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ι) (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hlo : ∀ v : ι → ℂ, (∀ i ∉ D, v i = 0) →
      (1/8000000000 : ℝ) * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, (∀ i ∉ D, v i = 0) → quadratic H v ≤ 256 * (∑ i, ‖v i‖ ^ 2)) :
    let P := pad D H
    let R := Polynomial.aeval P (residual (1/8000000000) 256 (10^8))
    let L := Polynomial.aeval P (inversePolynomial (1/8000000000) 256 (10^8))
    ‖R‖ ≤ 2*Real.exp (-138) ∧ ‖L‖ ≤ 16000000000 ∧
      P⁻¹ = L * ∑' m : ℕ, R^m := by
  intro P R L
  let g : ℝ := 1/8000000000
  have hg : 0 < g := by norm_num [g]
  have hgM : g < 256 := by norm_num [g]
  have hp := pad_isHermitian D hH
  have hb (v : ι → ℂ) := pad_bounds_on_support D H (show g ≤ 1 by norm_num [g])
    (by norm_num : (1:ℝ) ≤ 256) hlo hhi v
  have hroot : 69 / (10:ℝ)^8 < Real.sqrt (g/256) := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) supported_polynomial_budget.2.2.1
    rw [show g/256 = 1/(8000000000*256 : ℝ) by norm_num [g]]
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (69:ℝ)/10^8)] using h
  have hR : ‖R‖ ≤ 2*Real.exp (-138) := by
    refine (norm_residual_aeval_le P hp hg hgM (fun v => (hb v).1) (fun v => (hb v).2)
      (10^8)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    norm_num at hroot ⊢
    linarith only [hroot]
  have hL : ‖L‖ ≤ 16000000000 := by
    have h := norm_inversePolynomial_aeval_le P hp hg hgM (fun v => (hb v).1)
      (fun v => (hb v).2) (10^8)
    norm_num [g] at h
    exact h
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp
    (posDef_of_lower P hp hg (fun v => (hb v).1)).isUnit
  have hsmall : 2*Real.exp (-138) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (138:ℝ)]
  exact ⟨hR,hL,inv_eq_polynomial_mul_tsum P hdet hg hgM (10^8) (hR.trans_lt hsmall)⟩

/-- The grouped endpoint count pays the entire support weight of the
Chebyshev residual at the frozen rate. -/
theorem supported_short_residual_row_budget :
    let J : ℝ := (8*10^8+129)^4
    (13377*J) * Real.exp (8*frozenSpatialRate*50000*J) * (2*Real.exp (-138)) < Real.exp (-20) := by
  intro J
  have hθ : 8*frozenSpatialRate*50000*J < 25 := supported_polynomial_budget.1
  have hJ : 2*13377*J < Real.exp 93 := supported_polynomial_budget.2.1
  calc
    _ = (2*13377*J) * Real.exp (8*frozenSpatialRate*50000*J) * Real.exp (-138) := by ring
    _ < Real.exp 93 * Real.exp 25 * Real.exp (-138) := by
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hJ (Real.exp_le_exp.mpr hθ.le)
        (by positivity : 0 ≤ 2*13377*J) (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; norm_num

end SupportedInverse

end Mettapedia.QuantumTheory.YangMills.WilsonShortHistoryPrecision
