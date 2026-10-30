/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSourceGeometry

/-!
# Quantitative bad-factor costs in actual Wilson correction moments

Let G=WilsonKernelGlobalJets.globalFactorBudget, F3 and F4 be the existing
factor jet budgets, and N the two-layer kinetic dual budget. Put
D=2G+2F4+2pi F3. On principal roots, every local factor energy error has
absolute value at most beta^2 D times its masked output mass. Consequently

`E abs(badCorrectionEnergy_c) <= beta^2 D E badCorrectionMass_c`

under the unchanged full complementary Haar law. The nonnegative bad
output mass keeps the actual factor support and the solved coefficient
output. All its integrability is proved. It is not the input badProfile;
no independence, source transport or spatial inverse estimate identifies
the two quantities.

For 4<=alpha<=8 and beta>=1, the actual identity-background, zero-shift
correction has the unconditional source-mass bound

`E U_C^2 <= beta^3 C_global mass(A)`,

where `C_global=603pi^2*((13467/4)D F3^2 N+currentMomentBudget)`.
The same existing coefficient witness cancels the complete quadratic
score jet and preserves the actual Haar mean. Constants precede volume,
finite depth, selected coarsest roots and arbitrary source frames.
Every finer history and field-dependent kernel normalizer remains.

The sharper thermal theorem retains the explicit current-law source-ratio
hypothesis and the actual bad output mass. The coarse beta^3 estimate is
too large to pay a beta-sized signed reserve. Current-law ratio bounds,
rare output weights, fixed spatial estimates, curved/winding comparisons
and normalized bad-region interfaces remain analytic obligations. No
positive marginal reserve, RG gain, additive running or entrance is proved.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonBadCorrectionEnvelope
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedClassical
open SU2WilsonAveragedRegional SU2WilsonAveragedRootedHistory SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot SU2WilsonAveragedSmallFieldHessian
open WilsonHaarCompensation WilsonHaarCorrectionMoments WilsonCurrentScoreForcing
open WilsonBoundaryScoreForcing WilsonCurrentScoreRemainder WilsonCurrentScoreEnergy
open WilsonConditionalThird WilsonCurrentHessianRemainder WilsonKernelGlobalJets
open Mettapedia.Analysis.DirectionalTaylor
open Mettapedia.ProbabilityTheory.LocalConvexity
open WilsonCurrentScoreNormalForm WilsonCurrentWard

lemma factor_hessian_global (n j : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (f : FactorIndex n j) (B Y : HistoryTangent n j) (hB : ∀i,‖B i‖≤Real.pi) :
    |hessianProbe (chartFactor n j β α 1 f) Y Y B|≤
      2*β^2*globalFactorBudget*‖mask (factorSupport n j f) Y‖^2 :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α 1 f
  have hf:=analytic_chartFactor n j β α 1 f
  have hd:=P.iteratedFDeriv_comp_right hf B (by simp : (2:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 2 (F ∘ P) B=_ at hd
  rw [←chartFactor_project n j β α 1 f] at hd
  change |hessianProbe F Y Y B|≤_
  have he : hessianProbe F Y Y B=iteratedFDeriv ℝ 2 F B ![Y,Y]:=by
    simp only [hessianProbe,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [he,hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 2 F (P B)).le_opNorm (fun _ : Fin 2=>P Y)
  have hv : (fun i : Fin 2=>P (![Y,Y] i))=(fun _ : Fin 2=>P Y):=by
    funext i;fin_cases i <;> rfl
  rw [hv]
  have hPB : ∀i,‖P B i‖≤Real.pi:=by
    intro i
    rw [mask_apply]
    split_ifs
    · exact hB i
    · simpa only [norm_zero] using Real.pi_pos.le
  have hb:=chartFactor_second_global n hα0 hα8 hβ j 1 (P B) hPB f
  have hm:=mul_le_mul_of_nonneg_right hb (sq_nonneg ‖P Y‖)
  simp only [Real.norm_eq_abs,Fin.prod_univ_two] at hh
  dsimp only [F] at hh
  exact hh.trans (by nlinarith only [hm])

def badFactorBudget : ℝ:=2*globalFactorBudget+2*factorFourthBudget+2*Real.pi*factorThirdBudget

lemma badFactorBudget_pos : 0<badFactorBudget:=by
  unfold badFactorBudget
  positivity [globalFactorBudget_pos,factorFourthBudget_pos,factorThirdBudget_pos,Real.pi_pos]

theorem factor_energy_error_global (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (f : FactorIndex n j) (B Y : HistoryTangent n j) (hB : ∀i,‖B i‖≤Real.pi) :
    |factorEnergyError n j β α f B Y|≤β^2*badFactorBudget*‖mask (factorSupport n j f) Y‖^2 :=by
  let P:=mask (factorSupport n j f)
  let V:=amplitudeField B Y
  have hβ0 : 0≤β:=by linarith
  have hV:=amplitudeField_mask B Y (factorSupport n j f)
  have hBmask : ‖P B‖≤Real.pi:=by
    apply (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
    intro i
    rw [mask_apply]
    split_ifs
    · exact hB i
    · simpa only [norm_zero] using Real.pi_pos.le
  have h2:=factor_hessian_global n j hα0 hα8 hβ f B V hB
  have h0:=factor_second_mixed n j hα0 hα8 hβ f Y Y
  have h3:=chartFactor_third_masked n j (analytic_chartFactor n j β α 1)
    (chartFactor_third_all n hα0 hα8 hβ j 1 (identity_flat n)) f V B V
  have h3' : |iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0 ![B,V,V]|≤
      2*β*factorThirdBudget*Real.pi*‖P Y‖^2:=by
    have hmul:=mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hV hBmask (norm_nonneg _) (norm_nonneg _)) hV
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) Real.pi_pos.le))
      (by positivity [factorThirdBudget_pos] : 0≤2*β*factorThirdBudget)
    exact h3.trans (by nlinarith only [hmul])
  have h2' : |hessianProbe (chartFactor n j β α 1 f) V V B|≤
      2*β^2*globalFactorBudget*‖P Y‖^2:=by
    apply h2.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV 2)
      (by positivity [globalFactorBudget_pos])
  rw [factorEnergyError_eq]
  have ha:=abs_sub (hessianProbe (chartFactor n j β α 1 f) V V B-
    hessianProbe (chartFactor n j β α 1 f) Y Y 0)
    (iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0 ![B,V,V])
  have hab:=abs_sub (hessianProbe (chartFactor n j β α 1 f) V V B)
    (hessianProbe (chartFactor n j β α 1 f) Y Y 0)
  have hbeta : β≤β^2:=by nlinarith only [hβ]
  have hsmall:=mul_le_mul_of_nonneg_right hbeta
    (by positivity [factorFourthBudget_pos,factorThirdBudget_pos,Real.pi_pos] :
      0≤(2*factorFourthBudget+2*Real.pi*factorThirdBudget)*‖P Y‖^2)
  unfold badFactorBudget
  nlinarith only [ha,hab,h2',h0,h3',hsmall]

def badFactorMass (n j : ℕ) (r : ℝ) (B Y : HistoryTangent n j) : ℝ:=
  ∑f∈univ \ regularFactors n j r B,‖mask (factorSupport n j f) Y‖^2

lemma badFactorMass_nonneg (n j : ℕ) (r : ℝ) (B Y : HistoryTangent n j) :
    0≤badFactorMass n j r B Y:=sum_nonneg (fun _ _=>sq_nonneg _)

lemma badFactorMass_le (n j : ℕ) (r : ℝ) (B Y : HistoryTangent n j) :
    badFactorMass n j r B Y≤67*mass Y :=by
  apply (sum_le_sum_of_subset_of_nonneg (s:=univ \ regularFactors n j r B) (t:=univ)
    (subset_univ _) (fun f _ _=>sq_nonneg ‖mask (factorSupport n j f) Y‖)).trans
  exact sum_mask_square n j Y

theorem badEnergy_global (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (B Y : HistoryTangent n j) (hB : ∀i,‖B i‖≤Real.pi) :
    |badEnergy n j β α r B Y|≤β^2*badFactorBudget*badFactorMass n j r B Y :=by
  unfold badEnergy badFactorMass
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun f _=>factor_energy_error_global n j hα0 hα8 hβ f B Y hB)

lemma badFactorMass_eq (n j : ℕ) (r : ℝ) (B Y : HistoryTangent n j) :
    badFactorMass n j r B Y=
      ∑f : FactorIndex n j,if f∈regularFactors n j r B then 0 else
        ‖mask (factorSupport n j f) Y‖^2:=by
  simp only [badFactorMass,sdiff_eq_filter,sum_filter,ite_not]

def badCorrectionMass (n j : ℕ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (r : ℝ) (c : Fin 3) (B : Complement n j S→Vector) : ℝ:=
  badFactorMass n j r (complementL S B) (complementL S (axisField c (C c B)))

lemma badCorrectionMass_nonneg (n j : ℕ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (r : ℝ) (c : Fin 3) (B : Complement n j S→Vector) :
    0≤badCorrectionMass n j S C r c B:=badFactorMass_nonneg _ _ _ _ _

lemma badCorrectionMass_integrable (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (r : ℝ) (c : Fin 3) :
    Integrable (badCorrectionMass n j S C r c)
      (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  let L:=complementL S
  let Y:=(complementL S).comp ((axisFieldL c).comp (C c))
  change Integrable (fun B=>badFactorMass n j r (L B) (Y B)) (law H)
  have he : (fun B=>badFactorMass n j r (L B) (Y B))=
      fun B=>∑f : FactorIndex n j,if f∈regularFactors n j r (L B) then 0 else
        ‖mask (factorSupport n j f) (Y B)‖^2:=by
    funext B;exact badFactorMass_eq n j r (L B) (Y B)
  rw [he]
  apply integrable_finsetSum univ
  intro f _
  have hi : Integrable (fun B=>‖mask (factorSupport n j f) (Y B)‖^2) (law H):=
    WilsonHaarCorrectionMoments.integrable_continuous H _
      (((mask (factorSupport n j f)).continuous.comp Y.continuous).norm.pow 2)
  have hh:=hi.indicator (measurableSet_regular_factor n j r L f).compl
  apply hh.congr
  filter_upwards [] with B
  by_cases h : f∈regularFactors n j r (L B) <;> simp [h]

lemma complement_principal (n j : ℕ) (S : Finset (NoiseIndex n j))
    (B : Complement n j S→Vector) (hB : ∀i,‖B i‖≤Real.pi) :
    ∀i,‖complementL S B i‖≤Real.pi:=by
  intro i
  rw [complementL_apply]
  split_ifs
  · simpa only [norm_zero] using Real.pi_pos.le
  · exact hB _

theorem mean_abs_badCorrectionEnergy (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (r : ℝ) (c : Fin 3) :
    (∫B,|badCorrectionEnergy n j β α S C r c B|
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      β^2*badFactorBudget*(∫B,badCorrectionMass n j S C r c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  have hi:=(badCorrectionEnergy_integrable n j β α S C r c).abs
  have hm:=badCorrectionMass_integrable n j β α S C r c
  rw [←integral_const_mul]
  apply integral_mono_ae hi (hm.const_mul _)
  filter_upwards [law_root_bound H] with B hB
  exact badEnergy_global n j hα0 hα8 hβ (complementL S B)
    (complementL S (axisField c (C c B))) (complement_principal n j S B hB)

lemma badCorrectionMass_profile {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (r : ℝ) (c : Fin 3) (B : Complement n j S→Vector) :
    badCorrectionMass n j S C r c B≤
      (13467/4:ℝ)*β*factorThirdBudget^2*twoLayerBudget*selectedProfile n j S A B :=by
  have hh:=badFactorMass_le n j r (complementL S B) (complementL S (axisField c (C c B)))
  rw [WilsonCurrentScoreEnergy.Gaussian.complement_mass] at hh
  have hc:=mul_le_mul_of_nonneg_left (current_correction_mass_profile hα hα8 hβ n j S hS A C hsolve c B)
    (by norm_num : (0:ℝ)≤67)
  exact hh.trans (hc.trans_eq (by ring))

lemma mean_selectedProfile_global (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∫B,selectedProfile n j S A B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      67*Real.pi^2*mass A :=by
  let H:=fiberRawCost n j β α S
  let _:=law_probability H (contDiff_fiberRawCost n j β α S).continuous
  have hi : Integrable (selectedProfile n j S A) (law H):=
    WilsonHaarCorrectionMoments.integrable_continuous H _ (continuous_selectedProfile n j S A)
  have hm:=integral_mono_ae hi (integrable_const (μ:=law H) (67*Real.pi^2*mass A)) (by
    filter_upwards [law_root_bound H] with B hB
    exact selectedProfile_radius Real.pi_pos.le n j S A B
      (fun i _=>complement_principal n j S B hB i))
  rw [integral_const,probReal_univ,one_smul] at hm
  simpa only [H,law_fiberRawCost] using hm

theorem mean_abs_badCorrectionEnergy_profile {α β : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (r : ℝ) (c : Fin 3) :
    (∫B,|badCorrectionEnergy n j β α S C r c B|
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (13467/4:ℝ)*β^3*badFactorBudget*factorThirdBudget^2*twoLayerBudget*
        (∫B,selectedProfile n j S A B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  have hi:=badCorrectionMass_integrable n j β α S C r c
  have hp : Integrable (selectedProfile n j S A) (law H):=
    WilsonHaarCorrectionMoments.integrable_continuous H _ (continuous_selectedProfile n j S A)
  have hm:=integral_mono hi (hp.const_mul ((13467/4:ℝ)*β*factorThirdBudget^2*twoLayerBudget))
    (fun B=>badCorrectionMass_profile hα hα8 hβ n j S hS A C hsolve r c B)
  rw [integral_const_mul] at hm
  have he:=mul_le_mul_of_nonneg_left hm
    (by positivity [badFactorBudget_pos] : 0≤β^2*badFactorBudget)
  exact (mean_abs_badCorrectionEnergy n j (by linarith : 0≤α) hα8 hβ S C r c).trans
    (he.trans_eq (by ring))

def globalCorrectionBudget : ℝ:=603*Real.pi^2*
  ((13467/4:ℝ)*badFactorBudget*factorThirdBudget^2*twoLayerBudget+currentMomentBudget)

lemma globalCorrectionBudget_pos : 0<globalCorrectionBudget:=by
  unfold globalCorrectionBudget
  positivity [Real.pi_pos,badFactorBudget_pos,factorThirdBudget_pos,twoLayerBudget_pos,currentMomentBudget_pos]

theorem current_joint_global_moment {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      β^3*globalCorrectionBudget*mass A :=by
  let H:=fiberRawCost n j β α S
  let mu:=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0
  let P:=(∫B,selectedProfile n j S A B ∂mu)
  let D:=(13467/4:ℝ)*badFactorBudget*factorThirdBudget^2*twoLayerBudget
  have hD : 0≤D:=by dsimp [D];positivity [badFactorBudget_pos,factorThirdBudget_pos,twoLayerBudget_pos]
  have hp : 0≤P:=integral_nonneg (selectedProfile_nonneg n j S A)
  have hc (c : Fin 3) : (∫B,badCorrectionEnergy n j β α S C 0 c B ∂mu)≤D*β^3*P:=by
    have hi:=badCorrectionEnergy_integrable n j β α S C 0 c
    have he:=integral_mono hi hi.abs (fun B=>le_abs_self (badCorrectionEnergy n j β α S C 0 c B))
    exact he.trans ((mean_abs_badCorrectionEnergy_profile hα hα8 hβ n j S hS A C hsolve 0 c).trans_eq (by
      dsimp only [D,P,mu];ring))
  have hsum:=sum_le_sum (s:=univ) (fun c _=>hc c)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hh:=current_joint_regional_moment hα hα8 hβ (r:=0) le_rfl (by norm_num) n j S hS A C hsolve hzero
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,momentBudget,zero_mul,add_zero] at hh
  have hβ3 : β≤β^3:=le_self_pow₀ hβ (by decide)
  have ht:=mul_le_mul_of_nonneg_right hβ3
    (by positivity [currentMomentBudget_pos] : 0≤9*currentMomentBudget*P)
  have he : (∫B,(quadraticCorrection H C B)^2 ∂mu)≤β^3*(9*(D+currentMomentBudget))*P:=by
    change _≤3*(∑c : Fin 3,∫B,badCorrectionEnergy n j β α S C 0 c B ∂mu)+9*β*currentMomentBudget*P at hh
    nlinarith only [hh,hsum,ht]
  have hP:=mul_le_mul_of_nonneg_left (mean_selectedProfile_global n j β α S A)
    (by positivity [show 0≤β by linarith,currentMomentBudget_pos] : 0≤β^3*(9*(D+currentMomentBudget)))
  exact he.trans (hP.trans_eq (by dsimp only [globalCorrectionBudget,D];ring))

theorem exists_current_global_correction {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0+
        quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 ∧
      (∫B,(compensatedScore n j β α S A 0+quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 ∧
      (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤β^3*globalCorrectionBudget*mass A ∧
      (∀r c,(∫B,|badCorrectionEnergy n j β α S C r c B|
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
          β^2*badFactorBudget*(∫B,badCorrectionMass n j S C r c B
            ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)) :=by
  obtain ⟨C,hzero,hsolve,_hprofile,h0,h1,h2,hmean⟩:=
    exists_profile_bounded_current_normalForm hα hα8 hβ n j S hS A
  exact ⟨C,hzero,h0,h1,h2,hmean,current_joint_global_moment hα hα8 hβ n j S hS A C hsolve hzero,
    fun r c=>mean_abs_badCorrectionEnergy n j (by linarith) hα8 hβ S C r c⟩

theorem current_joint_thermal_output {α β b p ρ h : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b) (hp : 0≤p)
    (hfloor : (66*p)^2≤b) (hwindow : β≤2*b) (hbβ : b≤β) (hρ : 0<ρ)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (hsource : ∀f∈touching n j S,WilsonCurrentSourceGeometry.factorSourceRatio n j β α S f (ρ*β)≤Real.exp h)
    (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (thermalMomentBudget p+(9648/ρ)*momentBudget (2*p^2)*Real.exp (h-ρ*p^2/16))*mass A+
      3*β^2*badFactorBudget*(∑c : Fin 3,∫B,badCorrectionMass n j S C (p/Real.sqrt b) c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  have hh:=WilsonCurrentSourceGeometry.current_joint_thermal_source
    hα hα8 hβ hb hp hfloor hwindow hbβ hρ n j S hS hsource A C hsolve hzero
  have hc (c : Fin 3) :
      (∫B,badCorrectionEnergy n j β α S C (p/Real.sqrt b) c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      β^2*badFactorBudget*(∫B,badCorrectionMass n j S C (p/Real.sqrt b) c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0):=by
    have hi:=badCorrectionEnergy_integrable n j β α S C (p/Real.sqrt b) c
    exact (integral_mono hi hi.abs (fun B=>le_abs_self _)).trans
      (mean_abs_badCorrectionEnergy n j (by linarith) hα8 hβ S C (p/Real.sqrt b) c)
  have hs:=sum_le_sum (s:=univ) (fun c _=>hc c)
  rw [←mul_sum] at hs
  linarith only [hh,hs]

end Mettapedia.QuantumTheory.YangMills.WilsonBadCorrectionEnvelope
