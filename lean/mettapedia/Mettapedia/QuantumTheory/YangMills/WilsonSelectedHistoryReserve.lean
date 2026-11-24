/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonSelectedFactorResponse
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaExterior

/-!
# Signed response of selected Wilson history coordinates

Local Haar fluctuations enter the response through the contact and the
variance of the translated score. The affine part of the complete score
cancels at the aligned history. Quadratic chord moments and spatial
covariance control pay the remaining terms on the full pinned Haar law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset MeasureTheory
open scoped Classical ContDiff Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryReserve

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonCoordinates (Vector chartBall expChart expChart_zero quaternion haarPotential vectorCLM)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseConfig NoiseIndex)
open SU2WilsonAveragedRegional (FactorIndex factorSupport card_factorSupport_le collar)
open SU2WilsonAveragedRelativeEntropy (joinSelectedLinear)
open SU2WilsonAveragedSmallFieldHessian (deriv_ray deriv2_ray_at deriv2_sum
  haarPotential_ray_regular haarPotential_ray_second_bound)
open SU2HaarLaplace (coordinateMass)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonCurrentScoreForcing (mask mask_apply sum_mask_square)
open WilsonHistoryCollarConcentration (pinnedLaw curvedNoiseSourceRate curvedNoiseSourceRate_pos
  curvedShellBudget)
open WilsonCollarNormalization (pinnedLaw_chordMass_scaled_moment)
open WilsonReplicaPaths (volumeFactor volumeFactor_nonneg connectionThreshold one_le_connectionThreshold)
open WilsonReplicaChart (pathFlagBudget)
open WilsonReplicaExterior (curvedChartRate meanSeriesBound variance_pinnedLaw_factor_sum_le)
open WilsonHistoryLocalConfinement (curvedHessianRate curvedHessianRate_pos curvedRegularRadius)
open WilsonWeightedHistoryHessian (curvedRegularRadius_le rowBudget_pos)
open WilsonCollarSpatial (HistoryBounds)
open WilsonSelectedHistoryResponse (factorGroupRay rayFactor centeredFreeField selectedPins
  selectedLogCost rayCost contDiff_rayCost contDiff_rayFactor continuous_factorGroupRay_jets
  iteratedFDeriv_rayCost integral_law_rayCost_zero selectedLogCost_signed_second
  exists_cancelled_aligned_score coordinateMass_joinSelected)
open WilsonSelectedFactorResponse (jetCoefficient jetCoefficient_pos regularChordMass
  factorFreeRoots factorChordMass factorChordMass_nonneg scoreRemainderCoefficient
  factorScoreRemainder factorGroupRay_remainder_bounds continuous_factorScoreRemainder
  factorScoreRemainder_depends sum_factorAffineScore)
open WilsonPinnedIntegral (fill)
open StrongCouplingCrossing (Plaquette holonomy linkAt)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open _root_.ProbabilityTheory (variance variance_eq_sub variance_add_const variance_eq_integral)

variable {n j : ℕ} {S : Finset (NoiseIndex n j)}

/-- Thermal moment allowance for one actual factor with at most 33 roots. -/
def factorChordScale (α : ℝ) (j : ℕ) (uV uP : ℝ) : ℝ :=
  1+33 * |2*curvedShellBudget α j uV uP+1|

private theorem factorChordScale_nonneg (α : ℝ) (j : ℕ) (uV uP : ℝ) :
    0 ≤ factorChordScale α j uV uP := by unfold factorChordScale; positivity

private def momentRoots (S : Finset (NoiseIndex n j)) (f : FactorIndex n j) :
    Finset (↑(Sᶜ) : Type _) :=
  (factorFreeRoots S f).map
    ⟨fun i : Complement n j S => ⟨i.val,mem_compl.mpr i.property⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun i : (↑(Sᶜ) : Type _) => i.val) h)⟩

private theorem momentRoots_card (S : Finset (NoiseIndex n j)) (f : FactorIndex n j) :
    (momentRoots S f).card ≤ 33 := by
  rw [momentRoots,card_map,←card_map (Function.Embedding.subtype (fun i : NoiseIndex n j => i ∉ S))]
  refine (card_le_card ?_).trans (card_factorSupport_le n j f)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp hx).2

private theorem momentRoots_sum (S : Finset (NoiseIndex n j)) (f : FactorIndex n j)
    (x : NoiseConfig n j) :
    (∑ i ∈ momentRoots S f, ‖quaternion (x i)-1‖^2) =
      factorChordMass S f (fun i => x i) := by
  rw [momentRoots,sum_map]
  rfl

private theorem momentScale_le (S : Finset (NoiseIndex n j)) (α uV uP : ℝ) (f : FactorIndex n j) :
    1+|(2*curvedShellBudget α j uV uP+1)*(momentRoots S f).card| ≤
      factorChordScale α j uV uP := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (momentRoots S f).card : 0 ≤ ((momentRoots S f).card : ℝ))]
  have hcard : ((momentRoots S f).card : ℝ) ≤ 33 := by
    exact_mod_cast momentRoots_card S f
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hcard (abs_nonneg _)).trans_eq (mul_comm _ _)

private theorem factorChord_moment {α β uV uP : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (huV : 0 ≤ uV) (huP : 0 ≤ uP) (V : Field n)
    (hV : ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (ξ : NoiseConfig n j)
    (hξ : ∀ i ∈ collar n j Sᶜ, i ∉ Sᶜ → β*potential (ξ i) ≤ uP)
    (f : FactorIndex n j) (k : ℕ) :
    (∫ x, (factorChordMass S f (fun i => x i))^k ∂pinnedLaw n j β α V S ξ) ≤
      (k.factorial : ℝ)*(2*factorChordScale α j uV uP/(β*curvedNoiseSourceRate α j))^k*
        Real.exp 1 := by
  have h := pinnedLaw_chordMass_scaled_moment n j hα hβ huV huP V hV S ξ hξ (momentRoots S f) k
  dsimp only at h
  simp_rw [momentRoots_sum S f] at h
  apply h.trans
  have hσ := curvedNoiseSourceRate_pos hα j
  have hscale := momentScale_le S α uV uP f
  gcongr

private theorem continuous_factorChord (S : Finset (NoiseIndex n j)) (f : FactorIndex n j) :
    Continuous (fun x : NoiseConfig n j => factorChordMass S f (fun i => x i)) := by
  unfold factorChordMass
  fun_prop

/-- Coefficient of the `sqrt β` contact error per squared factor direction. -/
def contactLoss (α : ℝ) (j : ℕ) (uV uP : ℝ) : ℝ :=
  let σ := curvedNoiseSourceRate α j
  let a := factorChordScale α j uV uP
  jetCoefficient*(1+2*a*Real.exp 1/σ) +
    (2*(2*324*27^2)/regularChordMass^2)*(8*a^2*Real.exp 1/σ^2)

private theorem factorContact_error {α β uV uP : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hβ : 1 ≤ β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (V : Field n)
    (hV : ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (a A : S → Vector) (ha : ∀ i, ‖a i‖ ≤ (1/66:ℝ))
    (hξ : ∀ i ∈ collar n j Sᶜ, i ∉ Sᶜ → β*potential (selectedPins S a i) ≤ uP)
    (m : Complement n j S → Vector) (f : FactorIndex n j) :
    let μ := pinnedLaw n j β α V S (selectedPins S a)
    let w := ‖mask (factorSupport n j f) (joinSelectedLinear S (A,m))‖
    let H (x : NoiseConfig n j) := deriv (deriv (factorGroupRay β α V a A 1 m f (fun i => x i))) 0
    let H₀ := deriv (deriv (factorGroupRay β α V a A 1 m f 1)) 0
    |(∫ x, H x ∂μ)-H₀| ≤ contactLoss α j uV uP * Real.sqrt β * w^2 := by
  intro μ w H H₀
  let s (x : NoiseConfig n j) := factorChordMass S f (fun i => x i)
  let σ := curvedNoiseSourceRate α j
  let L := factorChordScale α j uV uP
  let D : ℝ := 2*(2*324*27^2)/regularChordMass^2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hσ : 0 < σ := curvedNoiseSourceRate_pos hα j
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hroot : 1 ≤ Real.sqrt β := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hβ
  have hs : Continuous s := continuous_factorChord S f
  have hH : Continuous H :=
    ((continuous_factorGroupRay_jets β α V a A 1 m f).2).comp
      (continuous_pi (fun i => continuous_apply i.val))
  have hm := factorChord_moment hα hβ0 huV huP V hV _ hξ f 1
  have hq := factorChord_moment hα hβ0 huV huP V hV _ hξ f 2
  have hm' : β*(∫ x, s x ∂μ) ≤ 2*L*Real.exp 1/σ := by
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul] at hm
    refine (mul_le_mul_of_nonneg_left hm hβ0.le).trans_eq ?_
    change β*(2*L/(β*σ)*Real.exp 1) = _
    field_simp
  have hq' : β^2*(∫ x, (s x)^2 ∂μ) ≤ 8*L^2*Real.exp 1/σ^2 := by
    refine (mul_le_mul_of_nonneg_left hq (sq_nonneg β)).trans_eq ?_
    change β^2*(2*(2*L/(β*σ))^2*Real.exp 1) = _
    field_simp
    ring
  let W (x : NoiseConfig n j) :=
    (jetCoefficient*Real.sqrt β*(1+β*s x) + D*β^2*(s x)^2)*w^2
  have hW : Continuous W := by dsimp only [W]; fun_prop
  have henv (x : NoiseConfig n j) : |H x-H₀| ≤ W x := by
    have h := (factorGroupRay_remainder_bounds S hα.le hα8 hβ V a A ha m f
      (fun i => x i)).2.2
    change |H x-H₀| ≤ (2*β*jetCoefficient*Real.sqrt (s x)+D*β^2*(s x)^2)*w^2 at h
    have hprod : (Real.sqrt β*Real.sqrt (s x))^2 = β*s x := by
      rw [mul_pow,Real.sq_sqrt hβ0.le,Real.sq_sqrt (factorChordMass_nonneg S f _)]
    have hsq : 2*(Real.sqrt β*Real.sqrt (s x)) ≤ 1+β*s x := by
      rw [←hprod]
      nlinarith only [sq_nonneg (Real.sqrt β*Real.sqrt (s x)-1)]
    refine h.trans (mul_le_mul_of_nonneg_right (add_le_add (show _ ≤ _ from ?_) le_rfl) (sq_nonneg w))
    have hh := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg jetCoefficient_pos.le (Real.sqrt_nonneg β))
    calc
      _ = jetCoefficient*Real.sqrt β*(2*(Real.sqrt β*Real.sqrt (s x))) := by
        linear_combination -2*jetCoefficient*Real.sqrt (s x)*(Real.sq_sqrt hβ0.le)
      _ ≤ _ := hh
  have hiW : (∫ x, W x ∂μ) =
      (jetCoefficient*Real.sqrt β*(1+β*(∫ x, s x ∂μ))+
        D*(β^2*(∫ x,(s x)^2 ∂μ)))*w^2 := by
    unfold W
    rw [integral_mul_const,integral_add
      (integrable_continuous_fun μ (by fun_prop)) (integrable_continuous_fun μ (by fun_prop)),
      integral_const_mul,integral_const_mul,integral_add
      (integrable_const _) (integrable_continuous_fun μ (hs.const_mul β)),
      integral_const_mul]
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
    ring
  calc
    _ = |∫ x, (H x-H₀) ∂μ| := by
      rw [integral_sub (integrable_continuous_fun μ hH) (integrable_const _)]
      simp
    _ ≤ ∫ x, |H x-H₀| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, W x ∂μ :=
      integral_mono (integrable_continuous_fun μ (hH.sub continuous_const).abs)
        (integrable_continuous_fun μ hW) henv
    _ = _ := hiW
    _ ≤ (jetCoefficient*Real.sqrt β*(1+2*L*Real.exp 1/σ)+D*(8*L^2*Real.exp 1/σ^2))*w^2 :=
      mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm')
          (mul_nonneg jetCoefficient_pos.le (Real.sqrt_nonneg β)))
        (mul_le_mul_of_nonneg_left hq' hD)) (sq_nonneg w)
    _ ≤ _ := by
      have hd := mul_le_mul_of_nonneg_right hroot (show 0 ≤ D*(8*L^2*Real.exp 1/σ^2) by positivity)
      dsimp only [contactLoss]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg w)
      calc
        _ ≤ jetCoefficient*Real.sqrt β*(1+2*L*Real.exp 1/σ)+(D*(8*L^2*Real.exp 1/σ^2))*Real.sqrt β :=
          add_le_add le_rfl (by simpa only [one_mul,mul_comm (Real.sqrt β)] using hd)
        _ = _ := by dsimp only [D,σ,L]; ring

/-- The local score variance allowance for a unit masked direction. -/
def scoreVarianceBudget (α : ℝ) (j : ℕ) (uV uP : ℝ) : ℝ :=
  8*scoreRemainderCoefficient^2*(factorChordScale α j uV uP)^2*Real.exp 1/
    (curvedNoiseSourceRate α j)^2

/-- The spatial covariance allowance of the actual factor sum, per unit
of squared factor weights and per `sqrt β`. -/
def scoreVarianceLoss (α : ℝ) (j : ℕ) (r uV uP : ℝ) : ℝ :=
  let rate := curvedChartRate α j
  let η := rate/32
  let C := Real.exp (rate/2) + 2*volumeFactor (η/8) j*
    Real.exp (5*η)*(meanSeriesBound α j rate (r^2/2) uV)^2
  67*volumeFactor (η/32) j*(scoreVarianceBudget α j uV uP)^(7/8:ℝ)*
    ((864+jetCoefficient)^2*C)^(1/8:ℝ)

private theorem mask_empty_support (f : FactorIndex n j)
    (hf : ¬(factorSupport n j f).Nonempty) (Y : NoiseIndex n j → Vector) :
    mask (factorSupport n j f) Y = 0 := by
  funext i
  rw [mask_apply,ite_eq_right (fun hi => hf ⟨i,hi⟩),Pi.zero_apply]

/-- Fluctuations of the entire nonlinear score remainder cost at most
`sqrt β` times the mass of its translated direction. -/
theorem variance_sum_factorScoreRemainder {α β r uV uP : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j)
    (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hthreshold : let rate := curvedChartRate α j
      connectionThreshold α (rate/32) (pathFlagBudget α j rate (r^2/2) uV) uV uP r j ≤ β)
    (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α j/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (hVbudget : β*θ^2/2 ≤ uV)
    (a A : S → Vector) (ha : ∀ i, ‖a i‖ < r)
    (hξ : ∀ i ∈ collar n j Sᶜ, i ∉ Sᶜ → β*potential (selectedPins S a i) ≤ uP)
    (m : Complement n j S → Vector) :
    let μ := pinnedLaw n j β α V S (selectedPins S a)
    let Y := joinSelectedLinear S (A,m)
    variance (fun x => ∑ f, factorScoreRemainder S β α V a A m f (fun i => x i)) μ ≤
      (67*scoreVarianceLoss α j r uV uP)*Real.sqrt β*coordinateMass Y := by
  intro μ Y
  let rate := curvedChartRate α j
  let η := rate/32
  let C := Real.exp (rate/2) + 2*volumeFactor (η/8) j*
    Real.exp (5*η)*(meanSeriesBound α j rate (r^2/2) uV)^2
  let J : Finset (FactorIndex n j) := univ.filter (fun f => (factorSupport n j f).Nonempty)
  let R (f : FactorIndex n j) (x : NoiseConfig n j) :=
    factorScoreRemainder S β α V a A m f (fun i => x i)
  let w (f : FactorIndex n j) := ‖mask (factorSupport n j f) Y‖
  let F (f : J) : C(NoiseConfig n j,ℝ) :=
    ⟨fun x => R f x/w f,
      ((continuous_factorScoreRemainder S β α V a A m f).comp
        (continuous_pi (fun i => continuous_apply i.val))).div_const _⟩
  let B := scoreVarianceBudget α j uV uP
  let L := 864+jetCoefficient
  have hβ : 1 ≤ β := (one_le_connectionThreshold α η _ uV uP r j).trans hthreshold
  have hβ0 := zero_lt_one.trans_le hβ
  have hsmall (i : S) : ‖a i‖ ≤ (1/66:ℝ) := by
    have hd := hrbound.trans (curvedRegularRadius_le α j)
    linarith only [ha i,hd,hr]
  have hpoint (f : FactorIndex n j) (x : NoiseConfig n j) :=
    factorGroupRay_remainder_bounds S hα.le hα8 hβ V a A hsmall m f (fun i => x i)
  have hp (i : NoiseIndex n j) (hi : i ∈ S) : selectedPins S a i ∈ chartBall r := by
    rw [selectedPins,dite_eq_left hi]
    exact ⟨a ⟨i,hi⟩,by simpa only [Metric.mem_ball,dist_zero_right] using ha ⟨i,hi⟩,rfl⟩
  have hdep (f : J) (x y : NoiseConfig n j)
      (h : ∀ i ∈ factorSupport n j f, x i = y i) : F f x = F f y := by
    exact congrArg (· / w f)
      (factorScoreRemainder_depends S β α V a A m f.val _ _ (fun i hi => h i.val hi))
  have hdivide {v b W : ℝ} (hv : 0 ≤ W) (hb : 0 ≤ b) (h : |v| ≤ b*W) : |v/W| ≤ b := by
    rcases hv.eq_or_lt with he | hp
    · rw [←he,div_zero,abs_zero]
      exact hb
    · rw [abs_div,abs_of_pos hp]
      exact (div_le_iff₀ hp).mpr h
  have hL : 0 ≤ L := by dsimp only [L]; positivity [jetCoefficient_pos]
  have hsup (f : J) (x : NoiseConfig n j) : |F f x| ≤ β*L :=
    hdivide (norm_nonneg _) (mul_nonneg hβ0.le hL) (hpoint f x).2.1
  have hR (f : J) (x : NoiseConfig n j) :
      |F f x| ≤ β*scoreRemainderCoefficient*
        factorChordMass S f.val (fun i => x i) := by
    have h := (hpoint f x).1
    change |R f x| ≤ β*scoreRemainderCoefficient*w f*factorChordMass S f (fun i => x i) at h
    rw [mul_right_comm _ (w f)] at h
    exact hdivide (norm_nonneg _) (by positivity [factorChordMass_nonneg S f (fun i => x i),
      show 0 ≤ scoreRemainderCoefficient from
        (mul_nonneg (by norm_num) jetCoefficient_pos.le).trans (le_max_left _ _)]) h
  have hVaction (p : Plaquette 4 n) : β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV :=
    ((HistoryBounds.curved hα hα8 hβ hthermal V hθ hθsmall hV).plaquette_le p).trans hVbudget
  have hvar (f : J) : variance (F f) μ ≤ B := by
    have hmem : MemLp (F f) 2 μ :=
      MemLp.of_bound (F f).continuous.aestronglyMeasurable ‖F f‖ (ae_of_all _ (F f).norm_coe_le_norm)
    rw [variance_eq_sub hmem]
    apply (sub_le_self _ (sq_nonneg _)).trans
    have h := integral_mono (integrable_continuous_fun μ ((F f).continuous.pow 2))
      (integrable_continuous_fun μ
        (((continuous_factorChord S f.val).pow 2).const_mul ((β*scoreRemainderCoefficient)^2)))
      (fun x => by
        rw [Pi.pow_apply,Pi.pow_apply,←mul_pow,←sq_abs (F f x)]
        exact pow_le_pow_left₀ (abs_nonneg (F f x)) (hR f x) 2)
    simp only [Pi.pow_apply] at h ⊢
    rw [integral_const_mul] at h
    apply h.trans
    have hm := factorChord_moment hα hβ0 huV huP V hVaction _ hξ f.val 2
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg (β*scoreRemainderCoefficient))).trans_eq ?_
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_one]
    dsimp only [B,scoreVarianceBudget]
    have hσ := curvedNoiseSourceRate_pos hα j
    field_simp
    ring
  have hB : 0 ≤ B := by unfold B scoreVarianceBudget; positivity
  have hJ (f : J) : (factorSupport n j f).Nonempty := (mem_filter.mp f.property).2
  have h := variance_pinnedLaw_factor_sum_le j hα hα8 hr hrbound huV huP hthermal hthreshold
    V hθ hθsmall hV hVbudget S _ hp hξ J hJ F (fun f => w f) hdep hB hL hsup hvar
  change variance (fun x => ∑ f : J, w f*F f x) μ ≤
    scoreVarianceLoss α j r uV uP*Real.sqrt β*∑ f : J, (w f)^2 at h
  have hzero {f : FactorIndex n j} {x : NoiseConfig n j} (he : w f = 0) : R f x = 0 := by
    have hx := (hpoint f x).2.1
    change |R f x| ≤ β*L*w f at hx
    rw [he,mul_zero] at hx
    exact abs_nonpos_iff.mp hx
  have hweight (f : J) (x : NoiseConfig n j) : w f*F f x = R f x := by
    change w f*(R f x/w f) = R f x
    by_cases hw : w f = 0
    · rw [hw,zero_mul,hzero hw]
    · field_simp
  have hS (x : NoiseConfig n j) : (∑ f : J, w f*F f x) = ∑ f, R f x := by
    simp_rw [hweight]
    calc
      _ = ∑ f ∈ J, R f x := sum_attach J (fun f => R f x)
      _ = _ := by
        dsimp only [J]
        rw [sum_filter]
        refine sum_congr rfl (fun f _ => ?_)
        by_cases hf : (factorSupport n j f).Nonempty
        · rw [ite_eq_left hf]
        · rw [ite_eq_right hf]
          exact (hzero (by dsimp only [w]; rw [mask_empty_support f hf,norm_zero])).symm
  rw [funext hS] at h
  have hmass : (∑ f : J, (w f)^2) ≤ 67*coordinateMass Y := by
    rw [show (∑ f : J, (w f.val)^2) = ∑ f ∈ J, (w f)^2 from
      sum_attach J (fun f => (w f)^2)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun f _ _ => sq_nonneg (w f))).trans
      (sum_mask_square n j Y)
  have hcoef : 0 ≤ scoreVarianceLoss α j r uV uP := by
    have hη : 0 < η := by
      dsimp only [η,rate,curvedChartRate]
      positivity [curvedHessianRate_pos hα j,rowBudget_pos]
    have hC : 0 ≤ C := by dsimp only [C]; positivity [volumeFactor_nonneg (by positivity : 0 < η/8) j]
    change 0 ≤ 67*volumeFactor (η/32) j*B^(7/8:ℝ)*(L^2*C)^(1/8:ℝ)
    positivity [volumeFactor_nonneg (by positivity : 0 < η/32) j]
  refine h.trans ((mul_le_mul_of_nonneg_left hmass (mul_nonneg hcoef (Real.sqrt_nonneg _))).trans_eq ?_)
  ring

/-- The two derivatives of the genuine ray on a free group field. -/
private theorem rayCost_jets_eq_factor_sums (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (B : Complement n j S → Vector) :
    let H := rayCost β α V a A 1 m
    let u := centeredFreeField 1 B
    fderiv ℝ H (0,B) (1,0) = ∑ f, deriv (factorGroupRay β α V a A 1 m f u) 0 ∧
    fderiv ℝ (fderiv ℝ H) (0,B) (1,0) (1,0) =
      ∑ f, deriv (deriv (factorGroupRay β α V a A 1 m f u)) 0 := by
  intro H u
  let F := rayFactor β α V a A 1 m
  let d : ℝ × (Complement n j S → Vector) := (1,0)
  have hfirst (f : FactorIndex n j) :
      fderiv ℝ (F f) (0,B) d = deriv (factorGroupRay β α V a A 1 m f u) 0 := by
    have h := deriv_ray ((contDiff_rayFactor β α V a A 1 m f).differentiable (by simp)) (0,B) d 0
    simpa only [d,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,zero_add,add_zero,
      F,rayFactor,u] using h.symm
  have hsecond (f : FactorIndex n j) :
      fderiv ℝ (fderiv ℝ (F f)) (0,B) d d = deriv (deriv (factorGroupRay β α V a A 1 m f u)) 0 := by
    have h := deriv2_ray_at ((contDiff_rayFactor β α V a A 1 m f).contDiffAt
      (x := (0,B)) |>.of_le (by simp)) d
    simpa only [d,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,zero_add,add_zero,
      F,rayFactor,u] using h.symm
  constructor
  · have h := iteratedFDeriv_rayCost β α V a A 1 m 1 (0,B)
    have hh := congrArg (fun T : ContinuousMultilinearMap ℝ
        (fun _ : Fin 1 => ℝ × (Complement n j S → Vector)) ℝ => T (fun _ => d)) h
    simp only [_root_.sum_apply,iteratedFDeriv_one_apply] at hh
    exact hh.trans (sum_congr rfl (fun f _ => hfirst f))
  · have h := iteratedFDeriv_rayCost β α V a A 1 m 2 (0,B)
    have hh := congrArg (fun T : ContinuousMultilinearMap ℝ
        (fun _ : Fin 2 => ℝ × (Complement n j S → Vector)) ℝ => T ![d,d]) h
    simp only [_root_.sum_apply,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    exact hh.trans (sum_congr rfl (fun f _ => hsecond f))

private theorem variance_pinnedLaw_eq_ray (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (F : NoiseConfig n j → ℝ) (hF : Measurable F) :
    let H := fun B => rayCost β α V a A 1 m (0,B)
    let T := fun B => fill S (selectedPins S a) (centeredFreeField 1 B)
    variance (F ∘ T) (WilsonHaarCompensation.law H) =
      variance F (pinnedLaw n j β α V S (selectedPins S a)) := by
  intro H T
  let μ := WilsonHaarCompensation.law H
  let ν := pinnedLaw n j β α V S (selectedPins S a)
  have hT : Measurable T := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ S
    · simp only [T,fill,dite_eq_left h]
      exact measurable_const
    · simp only [T,fill,dite_eq_right h,centeredFreeField,Pi.one_apply,mul_one]
      exact SU2WilsonCoordinates.continuous_expChart.measurable.comp (measurable_pi_apply _)
  change variance (F ∘ T) μ = variance F ν
  rw [variance_eq_integral (hF.comp hT).aemeasurable,variance_eq_integral hF.aemeasurable]
  have hmean : (∫ B, (F ∘ T) B ∂μ) = ∫ x, F x ∂ν :=
    integral_law_rayCost_zero β α V a A 1 m F hF
  rw [hmean]
  exact integral_law_rayCost_zero β α V a A 1 m (fun x => (F x-(∫ y,F y ∂ν))^2)
    ((hF.sub_const _).pow_const 2)

/-- The exact signed second derivative on the full pinned Haar law after
the free affine response has been canceled. -/
theorem selectedLogCost_full_law_second (β α : ℝ) (V : Field n) (a A : S → Vector)
    (ha : ∀ i, ‖a i‖ < Real.pi) (m : Complement n j S → Vector)
    (hcancel : fderiv ℝ (fun B => fderiv ℝ (rayCost β α V a A 1 m) (0,B) (1,0)) 0 = 0) :
    let μ := pinnedLaw n j β α V S (selectedPins S a)
    let C (f : FactorIndex n j) (x : NoiseConfig n j) :=
      deriv (deriv (factorGroupRay β α V a A 1 m f (fun i => x i))) 0
    let R (f : FactorIndex n j) (x : NoiseConfig n j) :=
      factorScoreRemainder S β α V a A m f (fun i => x i)
    deriv (deriv (fun t : ℝ => selectedLogCost S β α V (a+t • A))) 0 =
      (∑ f, ∫ x, C f x ∂μ) - variance (fun x => ∑ f, R f x) μ +
        deriv (deriv (fun t : ℝ => ∑ i, haarPotential (a i+t • A i))) 0 := by
  intro μ C R
  let E := Complement n j S → Vector
  let H := rayCost β α V a A 1 m
  let ν := WilsonHaarCompensation.law (fun B => H (0,B))
  let T := fun B : E => fill S (selectedPins S a) (centeredFreeField 1 B)
  let Rsum := fun x => ∑ f, R f x
  let c := ∑ f, deriv (factorGroupRay β α V a A 1 m f 1) 0
  have hC (f : FactorIndex n j) : Continuous (C f) :=
    (continuous_factorGroupRay_jets β α V a A 1 m f).2.comp
      (continuous_pi (fun i => continuous_apply i.val))
  have hR : Continuous Rsum := continuous_finsetSum _ (fun f _ =>
    (continuous_factorScoreRemainder S β α V a A m f).comp
      (continuous_pi (fun i => continuous_apply i.val)))
  have hT (B : E) (i : Complement n j S) : T B i.val = centeredFreeField 1 B i := by
    simp only [T,fill,dite_eq_right i.property]
  have hcontact (B : E) :
      fderiv ℝ (fderiv ℝ H) (0,B) (1,0) (1,0) = ∑ f, C f (T B) := by
    rw [(rayCost_jets_eq_factor_sums β α V a A m B).2]
    simp only [C,hT]
  have hscore (B : E) : fderiv ℝ H (0,B) (1,0) = (Rsum ∘ T) B+c := by
    have hz := sum_factorAffineScore S β α V a A m
      (fun i => vectorCLM (quaternion (centeredFreeField 1 B i)))
    rw [hcancel,zero_apply] at hz
    rw [(rayCost_jets_eq_factor_sums β α V a A m B).1]
    dsimp only [Rsum,R,Function.comp_apply,factorScoreRemainder,c]
    simp only [hT,sum_sub_distrib,hz,sub_zero,sub_add_cancel]
  have hI : (∫ B, (∑ f, C f (T B)) ∂ν) = ∑ f, ∫ x, C f x ∂μ := by
    rw [integral_law_rayCost_zero β α V a A 1 m (fun x => ∑ f, C f x)
      (continuous_finsetSum _ (fun f _ => hC f)).measurable]
    exact integral_finsetSum _ (fun f _ => integrable_continuous_fun μ (hC f))
  let _ : IsProbabilityMeasure ν :=
    WilsonHaarCompensation.law_probability _ ((contDiff_rayCost β α V a A 1 m).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hZ : Continuous (fun B : E => fderiv ℝ H (0,B) (1,0)) :=
    (((contDiff_rayCost β α V a A 1 m).continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hRT : Continuous (Rsum ∘ T) := by
    rw [show Rsum ∘ T = fun B => fderiv ℝ H (0,B) (1,0)-c by
      funext B; rw [hscore,add_sub_cancel_right]]
    exact hZ.sub continuous_const
  calc
    _ = (∫ B, fderiv ℝ (fderiv ℝ H) (0,B) (1,0) (1,0) ∂ν) -
          variance (fun B => fderiv ℝ H (0,B) (1,0)) ν +
          deriv (deriv (fun t : ℝ => ∑ i, haarPotential (a i+t • A i))) 0 :=
      selectedLogCost_signed_second β α V a A ha 1 m
    _ = _ := by
      rw [funext hcontact,hI,funext hscore,variance_add_const hRT.aestronglyMeasurable,
        variance_pinnedLaw_eq_ray β α V a A m Rsum hR.measurable]

/-- The two integrated errors in the signed response, per unit mass of
the complete translated direction and per `sqrt β`. -/
def responseLoss (α : ℝ) (j : ℕ) (r uV uP : ℝ) : ℝ :=
  67*(contactLoss α j uV uP+scoreVarianceLoss α j r uV uP)

/-- A coupling threshold for the signed response at fixed history depth.
The thermal budgets, chart radius, and depth are fixed parameters. -/
def responseThreshold (α : ℝ) (j : ℕ) (r uV uP : ℝ) : ℝ :=
  let γ := curvedHessianRate α j
  let rate := curvedChartRate α j
  max (4*(4194304+64*Real.exp 2)/γ)
    (max (connectionThreshold α (rate/32) (pathFlagBudget α j rate (r^2/2) uV) uV uP r j)
      (max (1024*Real.exp 2/γ) ((8*responseLoss α j r uV uP/γ)^2)))

/-- The selected logarithmic density of the actual Wilson history has a
positive signed second response on the thermally curved retained class.
All free roots are integrated against their full Haar law. The rate and
threshold are uniform over spatial volume and over selected sets, at
each fixed history depth. -/
theorem selectedLogCost_second_ge (j : ℕ) {α r uV uP : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    {β : ℝ} (hβlarge : responseThreshold α j r uV uP ≤ β)
    {n : ℕ} (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α j/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (hVbudget : β*θ^2/2 ≤ uV)
    (S : Finset (NoiseIndex n j)) (a A : S → Vector) (ha : ∀ i, ‖a i‖ < r)
    (hξ : ∀ i ∈ collar n j Sᶜ, i ∉ Sᶜ → β*potential (selectedPins S a i) ≤ uP) :
    (β*curvedHessianRate α j/4)*coordinateMass A ≤
      deriv (deriv (fun t : ℝ => selectedLogCost S β α V (a+t • A))) 0 := by
  let γ := curvedHessianRate α j
  let rate := curvedChartRate α j
  let K := responseLoss α j r uV uP
  have hγ : 0 < γ := curvedHessianRate_pos hα j
  have hthermal : 4*(4194304+64*Real.exp 2)/γ ≤ β :=
    (le_max_left _ _).trans hβlarge
  have hsecond := (le_max_right _ _).trans hβlarge
  have hconn : connectionThreshold α (rate/32) (pathFlagBudget α j rate (r^2/2) uV) uV uP r j ≤ β :=
    (le_max_left _ _).trans hsecond
  have hthird := (le_max_right _ _).trans hsecond
  have hexp : 1024*Real.exp 2/γ ≤ β := (le_max_left _ _).trans hthird
  have hK : (8*K/γ)^2 ≤ β := (le_max_right _ _).trans hthird
  have hβ : 1 ≤ β := (one_le_connectionThreshold α (rate/32) _ uV uP r j).trans hconn
  have hβpos := zero_lt_one.trans_le hβ
  have hexploss : 128*Real.exp 2 ≤ β*γ/8 := by
    have h := (div_le_iff₀ hγ).mp hexp
    linarith only [h]
  have hthermalLoss : K*Real.sqrt β ≤ β*γ/8 := by
    have h := (le_abs_self (8*K/γ)).trans
      (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hK)
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp h) (Real.sqrt_nonneg β)
    calc
      _ = ((8*K)*Real.sqrt β)/8 := by ring
      _ ≤ ((Real.sqrt β*γ)*Real.sqrt β)/8 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by rw [mul_right_comm _ γ,←pow_two,Real.sq_sqrt hβpos.le]
  let R := HistoryBounds.curved hα hα8 hβ hthermal V hθ hθsmall hV
  have hrad (i : S) : ‖a i‖ ≤ R.radius := by
    change ‖a i‖ ≤ curvedRegularRadius α j
    linarith only [ha i,hr,hrbound]
  have hsmall (i : S) : ‖a i‖ ≤ (1/66:ℝ) := (hrad i).trans R.radius_le
  have hpi (i : S) : ‖a i‖ < Real.pi := by linarith only [hsmall i,Real.two_le_pi]
  have hκ : 0 < β*R.lowerRate-64*Real.exp 2 := by
    change 0 < β*(γ/2)-64*Real.exp 2
    linarith only [hexploss,Real.exp_pos 2]
  obtain ⟨m,hcancel,haligned,_⟩ := exists_cancelled_aligned_score R a A hrad hκ
  let μ := pinnedLaw n j β α V S (selectedPins S a)
  let Y := joinSelectedLinear S (A,m)
  let w (f : FactorIndex n j) := ‖mask (factorSupport n j f) Y‖
  let C (f : FactorIndex n j) (u : Complement n j S → SU2) :=
    deriv (deriv (factorGroupRay β α V a A 1 m f u)) 0
  let L := contactLoss α j uV uP
  have hL : 0 ≤ L := by
    unfold L contactLoss
    positivity [jetCoefficient_pos,curvedNoiseSourceRate_pos hα j,factorChordScale_nonneg α j uV uP]
  have hC (f : FactorIndex n j) := factorContact_error hα hα8 hβ huV huP V
    (fun p => (R.plaquette_le p).trans hVbudget) a A hsmall hξ m f
  have hsum : (∑ f, C f 1)-(67*L)*Real.sqrt β*coordinateMass Y ≤
      ∑ f, ∫ x, C f (fun i => x i) ∂μ := by
    have he (f : FactorIndex n j) : C f 1-L*Real.sqrt β*(w f)^2 ≤ ∫ x, C f (fun i => x i) ∂μ := by
      have h := (abs_le.mp (hC f)).1
      change -(L*Real.sqrt β*(w f)^2) ≤ (∫ x, C f (fun i => x i) ∂μ)-C f 1 at h
      linarith only [h]
    have h := sum_le_sum (fun f (_ : f ∈ univ) => he f)
    simp only [sum_sub_distrib,←mul_sum] at h
    have hw : (∑ f, (w f)^2) ≤ 67*coordinateMass Y := sum_mask_square n j Y
    have hb := mul_le_mul_of_nonneg_left hw (mul_nonneg hL (Real.sqrt_nonneg β))
    linarith only [h,hb]
  have hcenter : (β*(γ/2)-64*Real.exp 2)*coordinateMass Y ≤ ∑ f, C f 1 := by
    let H := rayCost β α V a A 1 m
    let d : ℝ × (Complement n j S → Vector) := (1,0)
    have h := (rayCost_jets_eq_factor_sums β α V a A m 0).2
    have hu : centeredFreeField (1 : Complement n j S → SU2) 0 = 1 := by
      funext i
      simp only [centeredFreeField,Pi.zero_apply,Pi.one_apply,expChart_zero,mul_one]
    rw [hu] at h
    have hh := deriv2_ray_at ((contDiff_rayCost β α V a A 1 m).contDiffAt
      (x := (0,0)) |>.of_le (by simp)) d
    have hh' : deriv (deriv (fun t : ℝ => H (t,0))) 0 = ∑ f, C f 1 := by
      simpa only [d,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,zero_add,add_zero]
        using hh.trans h
    rw [←hh',coordinateMass_joinSelected S A m]
    exact haligned
  have hvar := variance_sum_factorScoreRemainder hα hα8 hr hrbound huV huP hthermal hconn V
    hθ hθsmall hV hVbudget a A ha hξ m
  have hhaar : -(64*Real.exp 2)*coordinateMass A ≤
      deriv (deriv (fun t : ℝ => ∑ i, haarPotential (a i+t • A i))) 0 := by
    have hunit (i : S) := (hsmall i).trans (by norm_num : (1/66:ℝ) ≤ 1)
    rw [deriv2_sum _ (fun i => haarPotential_ray_regular (hunit i) (A i))]
    unfold coordinateMass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h := (abs_le.mp (haarPotential_ray_second_bound (hunit i) (A i))).1
    simpa only [neg_mul] using h
  have hA : coordinateMass A ≤ coordinateMass Y := by
    rw [coordinateMass_joinSelected S A m]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg ‖m i‖)
  have hmass : 0 ≤ coordinateMass Y := sum_nonneg (fun i _ => sq_nonneg ‖Y i‖)
  have hk : β*γ/4 ≤ β*(γ/2)-128*Real.exp 2-K*Real.sqrt β := by
    linarith only [hexploss,hthermalLoss]
  calc
    _ ≤ (β*γ/4)*coordinateMass Y :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ (β*(γ/2)-128*Real.exp 2-K*Real.sqrt β)*coordinateMass Y :=
      mul_le_mul_of_nonneg_right hk hmass
    _ ≤ _ := by
      rw [selectedLogCost_full_law_second β α V a A hpi m hcancel]
      have hp := mul_le_mul_of_nonneg_left hA (show 0 ≤ 64*Real.exp 2 by positivity)
      dsimp only [K,responseLoss]
      change _ ≤ (∑ f, ∫ x, C f (fun i => x i) ∂μ) -
        variance (fun x => ∑ f, factorScoreRemainder S β α V a A m f (fun i => x i)) μ +
        deriv (deriv (fun t : ℝ => ∑ i, haarPotential (a i+t • A i))) 0
      linarith only [hcenter,hsum,hvar,hhaar,hp,show L = contactLoss α j uV uP from rfl]

end Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryReserve
