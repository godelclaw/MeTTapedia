/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHaarCorrectionMoments

/-!
# Local Hessian errors in actual Wilson correction moments

At the identity retained reference, selected coordinates zero and zero
complementary shift, colour
half turns imply `D3H(0)[B,axis_c y,axis_c z]=0`. Every actual normalized
history factor has the existing fourth jet budget F4. Keeping the Haar
amplitude, this makes the regular-factor Hessian error quadratic in the
root displacement. Each root enters at most 67 factors.

For radius `0<=r<=1/66`, the signed nonlinear remainder obeys
`R_c <= (201*beta*F4*r^2-4/3)*mass(Y_c)+badCorrectionEnergy_c`.
The bad energy is the signed sum of the same factor errors on factors
whose own support is not regular. The subtracted cubic factor responses
cancel in their complete sum. The separate input profile satisfies
`W <= 67*r^2*mass(A)+badProfile`; its nonnegative bad part vanishes if
only the selected source collar is regular. No global small-field event
or extensive history-energy estimate replaces the original law.

Put `T(u)=currentMomentBudget+(40401/4)*u*F4*F3^2*N`. Choose
`4<=alpha<=8,beta>=1,p>=0,b>0,b>=(66*p)^2,beta<=2*b` before volume,
finite depth, selected coarsest roots and arbitrary source frames. The
SAME coefficients, cancelling the complete mixed quadratic score jet
and preserving the actual Haar mean, satisfy

`E U^2 <= 1206*p^2*T(2*p^2)*mass(A)
           +9*beta*T(2*p^2)*E badProfile
           +3*sum_c E badCorrectionEnergy_c`.

Every expectation uses the actual full complementary Haar law, with all
finer histories and normalizers. Integrability of both local bad terms
is proved. The coefficient choice precedes b and p. Common raw beta and
alpha remain in the history; the thermal window is a hypothesis, not a
running-coupling theorem.

The regular contribution is volume- and depth-independent at fixed p.
The actual bad-term expectations remain unpaid. These root-coordinate
sectors are not automatically the frozen physical bad-field sectors.
Their gauge/centre/chart dictionary, curved and winding backgrounds,
fixed spatial output estimates, actual kinetic-relative q, sourced
minima and regional normalizers remain obligations. No positive signed
reserve, nonlinear RG gain, additive running, entrance or continuum
construction follows from this local comparison alone.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentHessianRemainder
open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonHaarCompensation WilsonCurrentWard
open Mettapedia.ProbabilityTheory.LogConcave
open Mettapedia.Analysis.DirectionalTaylor WilsonHaarCorrectionMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma third_halfTurn (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hinv : ∀r B,H (piHalfTurn r B)=H B) (r : Fin 3) (B Y Z : ι→Vector) :
    iteratedFDeriv ℝ 3 H 0 ![piHalfTurn r B,piHalfTurn r Y,piHalfTurn r Z]=
      iteratedFDeriv ℝ 3 H 0 ![B,Y,Z] :=by
  let L:=(piHalfTurn (ι:=ι) r).toContinuousLinearMap
  have he : H ∘ L=H:=funext (hinv r)
  have hh:=L.iteratedFDeriv_comp_right hH 0 (by simp : (3:ℕ∞ω)≤ω)
  rw [he,map_zero] at hh
  have ha:=congrArg (fun T=>T ![B,Y,Z]) hh
  have hv : (fun i : Fin 3=>L (![B,Y,Z] i))=![piHalfTurn r B,piHalfTurn r Y,piHalfTurn r Z]:=by
    ext i;fin_cases i <;> rfl
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hv] using ha.symm

omit [DecidableEq ι] in
lemma third_sameColour_zero (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hinv : ∀r B,H (piHalfTurn r B)=H B) (c : Fin 3) (B : ι→Vector) (y z : ι→ℝ) :
    iteratedFDeriv ℝ 3 H 0 ![B,axisField c y,axisField c z]=0 :=by
  let T:=iteratedFDeriv ℝ 3 H 0
  have haxis (i : Fin 3) (b : ι→ℝ) : T ![axisField i b,axisField c y,axisField c z]=0 :=by
    obtain ⟨r,hr⟩:=exists_ne i
    have hh:=third_halfTurn H hH hinv r (axisField i b) (axisField c y) (axisField c z)
    simp only [axisField_halfTurn] at hh
    have he : ![axisSign r i • axisField i b,axisSign r c • axisField c y,axisSign r c • axisField c z]=
        fun k : Fin 3=>![axisSign r i,axisSign r c,axisSign r c] k •
          ![axisField i b,axisField c y,axisField c z] k :=by ext k;fin_cases k <;> rfl
    rw [he,ContinuousMultilinearMap.map_smul_univ,Fin.prod_univ_three] at hh
    have hs : axisSign r i= -1:=by simp [axisSign,hr.symm]
    have hc : (axisSign r c)^2=1:=by unfold axisSign;split_ifs <;> norm_num
    change ((axisSign r i*axisSign r c*axisSign r c)*T ![axisField i b,axisField c y,axisField c z])=_ at hh
    rw [hs] at hh
    nlinarith only [hh,hc]
  have hsum : B=∑i : Fin 3,axisField i (fun l=>B l i):=(axisField_sum B).symm
  have he : T ![B,axisField c y,axisField c z]=
      ∑i : Fin 3,T ![axisField i (fun l=>B l i),axisField c y,axisField c z]:=by
    conv_lhs=>rw [hsum]
    change (T.curryLeft (∑i : Fin 3,axisField i (fun l=>B l i))) ![axisField c y,axisField c z]=_
    rw [map_sum]
    rfl
  change T ![B,axisField c y,axisField c z]=0
  rw [he]
  exact sum_eq_zero (fun i _=>haxis i _)


open WilsonCurrentScoreRemainder Mettapedia.Analysis.DirectionalTaylor

omit [DecidableEq ι] in
lemma hessianProbe_first_zero (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hinv : ∀r B,H (piHalfTurn r B)=H B) (c : Fin 3) (B : ι→Vector) (y z : ι→ℝ) :
    fderiv ℝ (hessianProbe H (axisField c y) (axisField c z)) 0 B=0 :=by
  have hh:=hessianProbe_jet H hH (axisField c y) (axisField c z) 0 1 ![B]
  have hv : Fin.snoc (Fin.snoc ![B] (axisField c y)) (axisField c z)=![B,axisField c y,axisField c z]:=by
    ext i;fin_cases i <;> rfl
  simp only [iteratedFDeriv_one_apply,hv,Matrix.cons_val_zero] at hh
  rw [hh]
  exact third_sameColour_zero H hH hinv c B y z


open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedRegional SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot
open WilsonBoundaryScoreForcing WilsonCurrentScoreForcing WilsonCurrentScoreEnergy
open WilsonConditionalThird
open WilsonConditionalCenter (logFactor)
open WilsonHaarSchurResponse SU2WilsonAveragedSmallFieldHessian Mettapedia.ProbabilityTheory.LocalConvexity

lemma factor_fourth_mixed (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (f : FactorIndex n j) (X B Y : HistoryTangent n j)
    (hX : ∀i∈factorSupport n j f,‖X i‖≤(1/66:ℝ)) :
    |iteratedFDeriv ℝ 4 (chartFactor n j β α 1 f) X ![B,B,Y,Y]|≤
      (2*β*factorFourthBudget)*‖mask (factorSupport n j f) B‖^2*‖mask (factorSupport n j f) Y‖^2 :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α 1 f
  have hf:=analytic_chartFactor n j β α 1 f
  have hd:=P.iteratedFDeriv_comp_right hf X (by simp : (4:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 4 (F ∘ P) X=_ at hd
  rw [←chartFactor_project n j β α 1 f] at hd
  change |iteratedFDeriv ℝ 4 F X ![B,B,Y,Y]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 4 F (P X)).le_opNorm (fun i : Fin 4=>P (![B,B,Y,Y] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at hh
  have hb:=chartFactor_fourth_bound n hα0 hα8 hβ j 1 (P X) (masked_chart_small n j _ X hX) f
  have hm:=mul_le_mul_of_nonneg_right hb
    (by positivity : 0≤‖P B‖*‖P B‖*‖P Y‖*‖P Y‖)
  exact hh.trans (by nlinarith only [hm])

def factorRemainder (n j : ℕ) (β α : ℝ) (f : FactorIndex n j)
    (B Y : HistoryTangent n j) : ℝ:=
  hessianProbe (chartFactor n j β α 1 f) Y Y B-
    hessianProbe (chartFactor n j β α 1 f) Y Y 0-
    fderiv ℝ (hessianProbe (chartFactor n j β α 1 f) Y Y) 0 B

lemma factor_remainder_bound (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀i∈factorSupport n j f,‖B i‖≤(1/66:ℝ)) :
    |factorRemainder n j β α f B Y|≤
      β*factorFourthBudget*‖mask (factorSupport n j f) B‖^2*‖mask (factorSupport n j f) Y‖^2 :=by
  let F:=chartFactor n j β α 1 f
  have hF:=analytic_chartFactor n j β α 1 f
  have hh:=quadratic_taylor_remainder_le (hessianProbe F Y Y) (hessianProbe_smooth F hF Y Y) B
    (K:=(2*β*factorFourthBudget)*‖mask (factorSupport n j f) B‖^2*‖mask (factorSupport n j f) Y‖^2) (by
      intro t ht
      rw [hessianProbe_jet F hF]
      have hv : Fin.snoc (Fin.snoc (fun _ : Fin 2=>B) Y) Y=![B,B,Y,Y]:=by
        ext i;fin_cases i <;> rfl
      rw [hv]
      apply factor_fourth_mixed n j hα0 hα8 hβ f (t • B) B Y
      intro i hi
      change ‖t • B i‖≤(1/66:ℝ)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      have ht1:=mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (B i))
      rw [one_mul] at ht1
      exact ht1.trans (hB i hi))
  change |factorRemainder n j β α f B Y|≤_ at hh
  exact hh.trans_eq (by ring)

lemma cost_hessianProbe_sum (n j : ℕ) (β α : ℝ) (Y : HistoryTangent n j) :
    hessianProbe (fixedChartCost n j β α 1) Y Y=
      fun B=>∑f : FactorIndex n j,hessianProbe (chartFactor n j β α 1 f) Y Y B :=by
  have he : fixedChartCost n j β α 1=fun B=>∑f : FactorIndex n j,chartFactor n j β α 1 f B:=by
    funext B;exact fixedCost_eq_sum_factorValue n j β α 1 (fun i=>expChart (B i))
  funext B
  unfold hessianProbe
  rw [he,hessian_sum _ (fun f=>(analytic_chartFactor n j β α 1 f).of_le (by simp))]

lemma cost_remainder_sum (n j : ℕ) (β α : ℝ) (B : HistoryTangent n j)
    (c : Fin 3) (y : NoiseIndex n j→ℝ) :
    hessianProbe (fixedChartCost n j β α 1) (axisField c y) (axisField c y) B-
      hessianProbe (fixedChartCost n j β α 1) (axisField c y) (axisField c y) 0=
      ∑f : FactorIndex n j,factorRemainder n j β α f B (axisField c y) :=by
  have hz:=hessianProbe_first_zero _ (contDiff_fixedChartCost n j β α 1)
    (fun r=>fixedChartCost_halfTurn n j β α r) c B y y
  rw [cost_hessianProbe_sum] at hz
  rw [fderiv_fun_sum (fun f _=>(hessianProbe_smooth _ (analytic_chartFactor n j β α 1 f) _ _).differentiable (by simp) 0)] at hz
  simp only [_root_.sum_apply] at hz
  simp only [factorRemainder,sum_sub_distrib,cost_hessianProbe_sum]
  rw [hz,sub_zero]

def regularFactors (n j : ℕ) (r : ℝ) (B : HistoryTangent n j) : Finset (FactorIndex n j):=
  univ.filter (fun f=>∀i∈factorSupport n j f,‖B i‖≤r)

def badRemainder (n j : ℕ) (β α r : ℝ) (B Y : HistoryTangent n j) : ℝ:=
  ∑f∈univ \ regularFactors n j r B,factorRemainder n j β α f B Y

lemma cost_hessian_local_split (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (B : HistoryTangent n j) (c : Fin 3) (y : NoiseIndex n j→ℝ) :
    hessianProbe (fixedChartCost n j β α 1) (axisField c y) (axisField c y) B-
      hessianProbe (fixedChartCost n j β α 1) (axisField c y) (axisField c y) 0≤
      67*β*factorFourthBudget*r^2*mass (axisField c y)+badRemainder n j β α r B (axisField c y) :=by
  let Y:=axisField c y
  let G:=regularFactors n j r B
  have hfact (f : FactorIndex n j) (hf : f∈G) :
      factorRemainder n j β α f B Y≤β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2:=by
    have hsmall : ∀i∈factorSupport n j f,‖B i‖≤r:=(mem_filter.mp hf).2
    have hmask' : ‖mask (factorSupport n j f) B‖≤r:=by
      apply (pi_norm_le_iff_of_nonneg hr).mpr
      intro i
      rw [mask_apply]
      split_ifs with hi
      · exact hsmall i hi
      · simpa only [norm_zero] using hr
    have hb:=factor_remainder_bound n j hα0 hα8 hβ f B Y (fun i hi=>(hsmall i hi).trans hr66)
    exact (le_abs_self _).trans (hb.trans (by
      have hm:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmask' 2)
        (by positivity [factorFourthBudget_pos] : 0≤β*factorFourthBudget*‖mask (factorSupport n j f) Y‖^2)
      nlinarith only [hm]))
  have hg : (∑f∈G,factorRemainder n j β α f B Y)≤67*β*factorFourthBudget*r^2*mass Y:=by
    have ha:=sum_le_sum hfact
    have he : (∑f∈G,β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2)≤
        β*factorFourthBudget*r^2*(∑f : FactorIndex n j,‖mask (factorSupport n j f) Y‖^2):=by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _=>sq_nonneg _))
        (by positivity [factorFourthBudget_pos])
    have hm:=mul_le_mul_of_nonneg_left (sum_mask_square n j Y)
      (by positivity [factorFourthBudget_pos] : 0≤β*factorFourthBudget*r^2)
    exact ha.trans (he.trans (by nlinarith only [hm]))
  rw [cost_remainder_sum]
  have he:=sum_sdiff (s₁:=G) (s₂:=univ) (f:=fun f=>factorRemainder n j β α f B Y) (subset_univ G)
  change _≤_+∑f∈univ \ G,factorRemainder n j β α f B Y
  linarith only [hg,he]


lemma amplitudeField_mask (B Y : ι→Vector) (S : Finset ι) :
    ‖mask S (amplitudeField B Y)‖≤‖mask S Y‖ :=by
  apply pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr
  intro i
  rw [mask_apply]
  split_ifs with hi
  · have hh : ‖amplitudeField B Y i‖≤‖Y i‖:=by
      simp only [amplitudeField,norm_smul,Real.norm_eq_abs,abs_of_nonneg (amplitude_bounds i B).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (amplitude_bounds i B).2 (norm_nonneg (Y i))
    exact hh.trans (by simpa only [mask_apply,ite_eq_left hi] using norm_le_pi_norm (mask S Y) i)
  · simp only [norm_zero];exact norm_nonneg _

lemma amplitudeField_mask_sub {r : ℝ} (B Y : ι→Vector) (S : Finset ι)
    (hB : ∀i∈S,‖B i‖≤r) :
    ‖mask S (amplitudeField B Y-Y)‖≤(r^2/3)*‖mask S Y‖ :=by
  apply pi_norm_le_iff_of_nonneg (by positivity) |>.mpr
  intro i
  rw [mask_apply]
  split_ifs with hi
  · have he : (amplitudeField B Y-Y) i=(amplitude i B-1) • Y i:=by
      simp only [amplitudeField,Pi.sub_apply,sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs]
    have hb:=(amplitude_sub_one i B).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hB i hi) 2) (by norm_num))
    apply (mul_le_mul_of_nonneg_right hb (norm_nonneg (Y i))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [mask_apply,ite_eq_left hi] using norm_le_pi_norm (mask S Y) i
  · simp only [norm_zero];positivity


open SU2WilsonAveragedPaths SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedKernel
open SU2WilsonAveragedRooted SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonJets WilsonCumulantVariance SU2WilsonAveragedSmallFieldVariance

lemma factor_second_bound (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (hmean : ∀l,(1/2:ℝ)≤‖mean (rootedChart n V B) l‖) (f : FactorIndex n 0) :
    ‖iteratedFDeriv ℝ 2 (logFactor n β α V f) B‖≤β*factorFourthBudget :=by
  have hβ0 : 0≤β:=by linarith
  cases f with
  | inl p=>
    have he : logFactor n β α V (.inl p)=β • (logFactor n 1 α V (.inl p)):=by
      funext Y
      simp only [logFactor,factorValue,Pi.smul_apply,smul_eq_mul,one_mul]
    rw [he,iteratedFDeriv_const_smul_apply ((analytic_logFactor n 1 α V (.inl p)).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ0]
    have hb:=finePlaquetteMark_jet_bound n V B hB p 2 (by decide)
    have heUnit : logFactor n 1 α V (.inl p)=(fun Y : Tangent n=>finePlaquetteMark n 0 V p Y):=by
      funext Y
      change (1:ℝ)*groupFinePlaquetteMark n 0 V p (fun i=>expChart (Y i))=_
      rw [one_mul,groupFinePlaquetteMark_expChart]
    rw [heUnit]
    norm_num at hb
    apply (mul_le_mul_of_nonneg_left hb hβ0).trans
    unfold factorFourthBudget
    nlinarith only [hβ0,mul_nonneg hβ0 kernelFourthBudget_pos.le]
  | inr l=>
    have hs:=mul_nonneg hα0 hβ0
    have hh:=norm_iteratedFDeriv_comp_le (analytic_relativeKernelCost (α*β) (V l))
      (contDiff_mean_rootedChart n V l) (by simp : (2:ℕ∞ω)≤ω) B
      (fun i hi=>kernel_fourth_budget hs (V l) _ (hmean l) (norm_mean_le _ l) i (hi.trans (by norm_num)))
      (fun i _ _=>rooted_mean_jet_bound n V B hB l i)
    change ‖iteratedFDeriv ℝ 2 (logFactor n β α V (.inr l)) B‖≤_ at hh
    apply hh.trans
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      one_mul,pow_succ,pow_zero]
    unfold factorFourthBudget
    have hs8:=mul_le_mul_of_nonneg_right hα8 hβ0
    have he:=mul_nonneg (by linarith only [hβ,hs8] : 0≤9*β-(α*β+1)) kernelFourthBudget_pos.le
    nlinarith only [he,hβ0,mul_nonneg hβ0 kernelFourthBudget_pos.le]



lemma new_kernel_second_bound (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (X : HistoryTangent n 1) (hX : ∀i,‖X i‖≤(1/66:ℝ))
    (l : Link 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 2 (fun B : HistoryTangent n 1=>
      kernelFactor n (α*β) 1 V (.inr l) (fun i=>expChart (B i))) X‖≤2*β*factorFourthBudget :=by
  let R:=referenceLift V
  let M : HistoryTangent n 1→ℍ:=
    (fun B : Tangent (doubleIndex n)=>mean (rootedChart (doubleIndex n) R B) l)∘topL n 1
  let v : HistoryTangent n 1→ℍ:=
    (fun B : Tangent n=>quaternion (rootedChart n V B l))∘olderL n 0
  let w : HistoryTangent n 1→ℍ:=fun _=>quaternion (R l)
  have htop (i : RootIndex (doubleIndex n)) : ‖topL n 1 X i‖≤(1/66:ℝ):=hX (.inr i)
  have hold (i : RootIndex n) : ‖olderL n 0 X i‖≤(1/66:ℝ):=hX (.inl i)
  have hM : JetBoundAt M X 6:=jet_comp_linear _ X (topL n 1) (norm_topL_le n 1)
    ⟨contDiff_mean_rootedChart _ R l,fun k=>rooted_mean_jet_bound _ R _
      (fun i=>(htop i).trans (by norm_num)) l k⟩
  have hv : JetBoundAt v X 3:=jet_comp_linear _ X (olderL n 0) (norm_olderL_le n 0)
    ⟨contDiff_quaternion_rootedChart n V l,fun k=>rooted_link_jet_bound n V _
      (fun i=>(hold i).trans (by norm_num)) l k⟩
  have hw : JetBoundAt w X 0:=jet_const X (R l)
  have hb:=factor_second_bound (doubleIndex n) hα0 hα8 hβ R (topL n 1 X)
    (fun i=>(htop i).trans (by norm_num)) (fun e=>rooted_mean_half _ R _ htop e) (.inr l)
  have hbase:=norm_jet_comp_linear_le (logFactor (doubleIndex n) β α R (.inr l))
    (analytic_logFactor _ _ _ _ _) (topL n 1) (norm_topL_le n 1) X 2
  have hpair:=inner_jet_at v M X (by norm_num) (by norm_num) hv hM 2
  have hconst:=inner_jet_at w M X (by norm_num) (by norm_num) hw hM 2
  let f : HistoryTangent n 1→ℝ:=(logFactor (doubleIndex n) β α R (.inr l))∘topL n 1
  let d : HistoryTangent n 1→ℝ:=fun B=>⟪v B,M B⟫_ℝ-⟪w B,M B⟫_ℝ
  have hd : ContDiff ℝ ω d:= (hv.1.inner ℝ hM.1).sub (hw.1.inner ℝ hM.1)
  have hfn : ContDiff ℝ ω f:= (analytic_logFactor _ _ _ _ _).comp (topL n 1).contDiff
  have he : (fun B : HistoryTangent n 1=>kernelFactor n (α*β) 1 V (.inr l) (fun i=>expChart (B i)))=
      f-(α*β) • d :=by
    funext B
    exact relativeKernelCost_change_retained (α*β) (M B) (rootedChart n V (olderL n 0 B) l) (R l)
  rw [he]
  rw [iteratedFDeriv_sub_apply (i:=2) (f:=f) (g:=(α*β) • d)
    (hfn.of_le (by simp)).contDiffAt
    (((contDiff_const : ContDiff ℝ ω (fun _ : HistoryTangent n 1=>(α*β))).smul hd).of_le (by simp)).contDiffAt]
  rw [iteratedFDeriv_const_smul_apply (hd.of_le (by simp)).contDiffAt]
  have hD : ‖iteratedFDeriv ℝ 2 d X‖≤7857 :=by
    change ‖iteratedFDeriv ℝ 2 ((fun B=>⟪v B,M B⟫_ℝ)-(fun B=>⟪w B,M B⟫_ℝ)) X‖≤7857
    rw [iteratedFDeriv_sub_apply (i:=2) ((hv.1.inner ℝ hM.1).of_le (by simp)).contDiffAt
      ((hw.1.inner ℝ hM.1).of_le (by simp)).contDiffAt]
    have ht:=norm_sub_le (iteratedFDeriv ℝ 2 (fun B=>⟪v B,M B⟫_ℝ) X)
      (iteratedFDeriv ℝ 2 (fun B=>⟪w B,M B⟫_ℝ) X)
    norm_num at hpair hconst
    linarith only [ht,hpair,hconst]
  have hn:=norm_sub_le (iteratedFDeriv ℝ 2 f X) ((α*β) • iteratedFDeriv ℝ 2 d X)
  have hβ0 : 0≤β:=by linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα0 hβ0)] at hn
  have hs:=mul_le_mul_of_nonneg_right hα8 hβ0
  have hp:=mul_le_mul_of_nonneg_left hD (mul_nonneg hα0 hβ0)
  have hBudget : 62856≤factorFourthBudget:=by
    unfold factorFourthBudget
    nlinarith only [kernelFourthBudget_pos]
  have hb0 : ‖iteratedFDeriv ℝ 2 f X‖≤β*factorFourthBudget:=hbase.trans hb
  nlinarith only [hn,hb0,hp,hs,hβ0,mul_nonneg hβ0 (sub_nonneg.mpr hBudget)]



lemma chartFactor_second_bound (n : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) :
    ∀j (V : Field n) (X : HistoryTangent n j) (_hX : ∀i,‖X i‖≤(1/66:ℝ)) (f : FactorIndex n j),
    ‖iteratedFDeriv ℝ 2 (chartFactor n j β α V f) X‖≤2*β*factorFourthBudget :=by
  intro j
  induction j with
  | zero=>
    intro V X hX f
    have hb:=factor_second_bound n hα0 hα8 hβ V X (fun i=>(hX i).trans (by norm_num))
      (fun e=>rooted_mean_half n V X hX e) f
    exact hb.trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorFourthBudget_pos.le])
  | succ j ih=>
    intro V X hX f
    cases f with
    | inl p=>
      rw [fine_factor_top]
      have hc:=norm_jet_comp_linear_le (logFactor (scaleIndex n (j+1)) β α (referenceFamily n V (j+1)) (.inl p))
        (analytic_logFactor _ _ _ _ _) (topL n (j+1)) (norm_topL_le n (j+1)) X 2
      have hx:=proj_chart_small (topL n (j+1)) (norm_topL_le n (j+1)) X hX
      have hb:=factor_second_bound _ hα0 hα8 hβ (referenceFamily n V (j+1)) (topL n (j+1) X)
        (fun i=>(hx i).trans (by norm_num)) (fun e=>rooted_mean_half _ _ _ hx e) (.inl p)
      exact (hc.trans hb).trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorFourthBudget_pos.le])
    | inr k=>cases k with
      | inl k=>
        rw [older_kernel_factor]
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor n j β α V (.inr k))
          (olderL n j) (norm_olderL_le n j) X 2).trans
          (ih V (olderL n j X) (proj_chart_small (olderL n j) (norm_olderL_le n j) X hX) (.inr k))
      | inr l=>
        rw [new_kernel_pair]
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor_one _ β α _ (.inr (.inr l)))
          (lastPairL n j) (norm_lastPairL_le n j) X 2).trans
          (new_kernel_second_bound _ hα0 hα8 hβ _ _ (proj_chart_small (lastPairL n j) (norm_lastPairL_le n j) X hX) l)


/-- A factor's mixed Hessian only sees the chart point and directions
on its actual support. This estimate permits curved retained fields. -/
lemma chartFactor_second_mixed (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (f : FactorIndex n j) (B Y Z : HistoryTangent n j)
    (hB : ∀ i ∈ factorSupport n j f, ‖B i‖ ≤ (1/66:ℝ)) :
    |hessianProbe (chartFactor n j β α V f) Y Z B|≤
      (2*β*factorFourthBudget)*‖mask (factorSupport n j f) Y‖*‖mask (factorSupport n j f) Z‖ :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α V f
  have hf:=analytic_chartFactor n j β α V f
  have hd:=P.iteratedFDeriv_comp_right hf B (by simp : (2:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 2 (F ∘ P) B=_ at hd
  rw [←chartFactor_project n j β α V f] at hd
  have he : hessianProbe F Y Z B=iteratedFDeriv ℝ 2 F B ![Y,Z]:=by
    simp [hessianProbe,iteratedFDeriv_two_apply]
  change |hessianProbe F Y Z B|≤_
  rw [he,hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 2 F (P B)).le_opNorm (fun i : Fin 2=>P (![Y,Z] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hb:=chartFactor_second_bound n hα0 hα8 hβ j V (P B) (masked_chart_small n j _ B hB) f
  have hm:=mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg (P Y)) (norm_nonneg (P Z)))
  exact hh.trans (by nlinarith only [hm])

lemma factor_second_mixed (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (f : FactorIndex n j) (Y Z : HistoryTangent n j) :
    |hessianProbe (chartFactor n j β α 1 f) Y Z 0|≤
      (2*β*factorFourthBudget)*‖mask (factorSupport n j f) Y‖*‖mask (factorSupport n j f) Z‖ :=
  chartFactor_second_mixed n j hα0 hα8 hβ 1 f 0 Y Z (by simp)

lemma factor_amplitude_difference (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀i∈factorSupport n j f,‖B i‖≤r) :
    |hessianProbe (chartFactor n j β α 1 f) (amplitudeField B Y) (amplitudeField B Y) 0-
      hessianProbe (chartFactor n j β α 1 f) Y Y 0|≤
      (4/3:ℝ)*β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2 :=by
  let V:=amplitudeField B Y
  let P:=mask (factorSupport n j f)
  let Q:=fderiv ℝ (fderiv ℝ (chartFactor n j β α 1 f)) 0
  have he : Q V V-Q Y Y=Q (V-Y) V+Q Y (V-Y):=by simp only [map_sub,_root_.sub_apply];ring
  change |Q V V-Q Y Y|≤_
  rw [he]
  have hb1:=factor_second_mixed n j hα0 hα8 hβ f (V-Y) V
  have hb2:=factor_second_mixed n j hα0 hα8 hβ f Y (V-Y)
  have hsub : ‖P (V-Y)‖≤(r^2/3)*‖P Y‖:=amplitudeField_mask_sub B Y _ hB
  have hV : ‖P V‖≤‖P Y‖:=amplitudeField_mask B Y _
  have hm1:=mul_le_mul hsub hV (norm_nonneg (P V)) (by positivity : 0≤(r^2/3)*‖P Y‖)
  have hm1':=mul_le_mul_of_nonneg_left hm1 (by positivity [factorFourthBudget_pos] : 0≤2*β*factorFourthBudget)
  have hm2:=mul_le_mul_of_nonneg_left hsub (by positivity [factorFourthBudget_pos] : 0≤(2*β*factorFourthBudget)*‖P Y‖)
  have hab:=abs_add_le (Q (V-Y) V) (Q Y (V-Y))
  change |Q (V-Y) V|≤_ at hb1
  change |Q Y (V-Y)|≤_ at hb2
  nlinarith only [hab,hb1,hb2,hm1',hm2]

def factorEnergyError (n j : ℕ) (β α : ℝ) (f : FactorIndex n j)
    (B Y : HistoryTangent n j) : ℝ:=
  factorRemainder n j β α f B (amplitudeField B Y)+
    hessianProbe (chartFactor n j β α 1 f) (amplitudeField B Y) (amplitudeField B Y) 0-
      hessianProbe (chartFactor n j β α 1 f) Y Y 0

lemma factor_energy_error_bound (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀i∈factorSupport n j f,‖B i‖≤r) :
    |factorEnergyError n j β α f B Y|≤
      3*β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2 :=by
  have hb:=factor_remainder_bound n j hα0 hα8 hβ f B (amplitudeField B Y)
    (fun i hi=>(hB i hi).trans hr66)
  have hB' : ‖mask (factorSupport n j f) B‖≤r:=by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    rw [mask_apply]
    split_ifs with hi
    · exact hB i hi
    · simpa only [norm_zero] using hr
  have hV:=amplitudeField_mask B Y (factorSupport n j f)
  have hm:=mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB' 2)
    (pow_le_pow_left₀ (norm_nonneg _) hV 2) (sq_nonneg _) (sq_nonneg _)
  have hm':=mul_le_mul_of_nonneg_left hm (by positivity [factorFourthBudget_pos] : 0≤β*factorFourthBudget)
  have ha:=factor_amplitude_difference n j hα0 hα8 hβ f B Y hB
  have hab:=abs_add_le (factorRemainder n j β α f B (amplitudeField B Y))
    (hessianProbe (chartFactor n j β α 1 f) (amplitudeField B Y) (amplitudeField B Y) 0-
      hessianProbe (chartFactor n j β α 1 f) Y Y 0)
  have he : factorEnergyError n j β α f B Y=factorRemainder n j β α f B (amplitudeField B Y)+
      (hessianProbe (chartFactor n j β α 1 f) (amplitudeField B Y) (amplitudeField B Y) 0-
        hessianProbe (chartFactor n j β α 1 f) Y Y 0):=by unfold factorEnergyError;ring
  rw [he]
  have hp : 0≤β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2:=by positivity [factorFourthBudget_pos]
  nlinarith only [hab,hb,hm',ha,hp]


lemma cost_energy_error_sum (n j : ℕ) (β α : ℝ) (B : HistoryTangent n j)
    (c : Fin 3) (y : NoiseIndex n j→ℝ) :
    hessianProbe (fixedChartCost n j β α 1) (amplitudeField B (axisField c y))
        (amplitudeField B (axisField c y)) B-
      hessianProbe (fixedChartCost n j β α 1) (axisField c y) (axisField c y) 0=
      ∑f : FactorIndex n j,factorEnergyError n j β α f B (axisField c y) :=by
  have hr:=cost_remainder_sum n j β α B c (fun i=>amplitude i B*y i)
  rw [←amplitudeField_axis] at hr
  simp only [factorEnergyError,sum_sub_distrib,sum_add_distrib]
  rw [←hr]
  simp only [cost_hessianProbe_sum]
  ring

def badEnergy (n j : ℕ) (β α r : ℝ) (B Y : HistoryTangent n j) : ℝ:=
  ∑f∈univ \ regularFactors n j r B,factorEnergyError n j β α f B Y

lemma cost_hessian_amplitude_local_split (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (B : HistoryTangent n j) (c : Fin 3) (y : NoiseIndex n j→ℝ) :
    hessianProbe (fixedChartCost n j β α 1) (amplitudeField B (axisField c y))
        (amplitudeField B (axisField c y)) B-
      hessianProbe (fixedChartCost n j β α 1) (axisField c y) (axisField c y) 0≤
      201*β*factorFourthBudget*r^2*mass (axisField c y)+badEnergy n j β α r B (axisField c y) :=by
  let Y:=axisField c y
  let G:=regularFactors n j r B
  have hfact (f : FactorIndex n j) (hf : f∈G) :
      factorEnergyError n j β α f B Y≤3*β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2:=by
    exact (le_abs_self _).trans (factor_energy_error_bound n j hα0 hα8 hβ hr hr66 f B Y (mem_filter.mp hf).2)
  have hg : (∑f∈G,factorEnergyError n j β α f B Y)≤201*β*factorFourthBudget*r^2*mass Y:=by
    have ha:=sum_le_sum hfact
    have he : (∑f∈G,3*β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2)≤
        3*β*factorFourthBudget*r^2*(∑f : FactorIndex n j,‖mask (factorSupport n j f) Y‖^2):=by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _=>sq_nonneg _))
        (by positivity [factorFourthBudget_pos])
    have hm:=mul_le_mul_of_nonneg_left (sum_mask_square n j Y)
      (by positivity [factorFourthBudget_pos] : 0≤3*β*factorFourthBudget*r^2)
    exact ha.trans (he.trans (by nlinarith only [hm]))
  rw [cost_energy_error_sum]
  have he:=sum_sdiff (s₁:=G) (s₂:=univ) (f:=fun f=>factorEnergyError n j β α f B Y) (subset_univ G)
  change _≤_+∑f∈univ \ G,factorEnergyError n j β α f B Y
  linarith only [hg,he]


lemma factorEnergyError_eq (n j : ℕ) (β α : ℝ) (f : FactorIndex n j)
    (B Y : HistoryTangent n j) :
    factorEnergyError n j β α f B Y=
      hessianProbe (chartFactor n j β α 1 f) (amplitudeField B Y) (amplitudeField B Y) B-
      hessianProbe (chartFactor n j β α 1 f) Y Y 0-
      iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0 ![B,amplitudeField B Y,amplitudeField B Y] :=by
  have hh:=hessianProbe_jet (chartFactor n j β α 1 f) (analytic_chartFactor n j β α 1 f)
    (amplitudeField B Y) (amplitudeField B Y) 0 1 ![B]
  have hv : Fin.snoc (Fin.snoc ![B] (amplitudeField B Y)) (amplitudeField B Y)=
      ![B,amplitudeField B Y,amplitudeField B Y]:=by ext i;fin_cases i <;> rfl
  simp only [iteratedFDeriv_one_apply,hv,Matrix.cons_val_zero] at hh
  unfold factorEnergyError factorRemainder
  rw [hh]
  ring

lemma continuous_factorEnergyError (n j : ℕ) (β α : ℝ) (f : FactorIndex n j) :
    Continuous (fun p : HistoryTangent n j×HistoryTangent n j=>factorEnergyError n j β α f p.1 p.2) :=by
  simp only [factorEnergyError_eq,hessianProbe]
  have hF:=analytic_chartFactor n j β α 1 f
  have hD:=((hF.fderiv_right (m:=ω) (by simp)).fderiv_right (m:=ω) (by simp)).continuous
  have hV:=continuous_amplitudeField (ι:=NoiseIndex n j)
  have ht : Continuous (fun p : HistoryTangent n j×HistoryTangent n j=>
      iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0 ![p.1,amplitudeField p.1 p.2,amplitudeField p.1 p.2]) :=by
    apply (iteratedFDeriv ℝ 3 (chartFactor n j β α 1 f) 0).cont.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact hV
    · exact hV
  exact (((hD.comp continuous_fst).clm_apply hV).clm_apply hV).sub
    (((continuous_const.clm_apply continuous_snd).clm_apply continuous_snd)) |>.sub ht

lemma measurableSet_regular_factor {I : Type*} [Fintype I] [DecidableEq I]
    (n j : ℕ) (r : ℝ) (L : (I→Vector)→L[ℝ] HistoryTangent n j) (f : FactorIndex n j) :
    MeasurableSet {B | f∈regularFactors n j r (L B)} :=by
  have he : {B | f∈regularFactors n j r (L B)}=
      {B | ∀i∈factorSupport n j f,‖L B i‖≤r}:=by ext B;simp [regularFactors]
  rw [he]
  simpa only [Set.ofPred_forall,Function.comp_def] using
    (isClosed_iInter (fun i=>isClosed_iInter (fun _ : i∈factorSupport n j f=>
      isClosed_le (((continuous_apply i).comp L.continuous).norm) (continuous_const (y:=r))))).measurableSet

lemma badEnergy_eq (n j : ℕ) (β α r : ℝ) (B Y : HistoryTangent n j) :
    badEnergy n j β α r B Y=
      ∑f : FactorIndex n j,if f∈regularFactors n j r B then 0 else factorEnergyError n j β α f B Y :=by
  simp only [badEnergy,sdiff_eq_filter,sum_filter,ite_not]


open WilsonCurrentScoreNormalForm

def badProfile (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (r : ℝ)
    (B : Complement n j S→Vector) : ℝ:=
  ∑f∈univ \ regularFactors n j r (complementL S B),
    ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
      ‖mask (factorSupport n j f) (activeProjection n j (complementL S B))‖^2

lemma badProfile_nonneg (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (r : ℝ)
    (B : Complement n j S→Vector) : 0≤badProfile n j S A r B:=sum_nonneg (fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma selectedProfile_local_split {r : ℝ} (hr : 0≤r) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) (B : Complement n j S→Vector) :
    selectedProfile n j S A B≤67*r^2*mass A+badProfile n j S A r B :=by
  let D:=joinSelectedLinear S (A,0)
  let X:=complementL S B
  let U:=activeProjection n j X
  let G:=regularFactors n j r X
  let w (f : FactorIndex n j):=‖mask (factorSupport n j f) D‖^2*‖mask (factorSupport n j f) U‖^2
  have hf (f : FactorIndex n j) (hf : f∈G) : w f≤r^2*‖mask (factorSupport n j f) D‖^2:=by
    have hsmall : ∀i∈factorSupport n j f,‖X i‖≤r:=(mem_filter.mp hf).2
    have hmask : ‖mask (factorSupport n j f) U‖≤r:=by
      apply (pi_norm_le_iff_of_nonneg hr).mpr
      intro i
      rw [mask_apply]
      split_ifs with hi
      · exact (active_norm_coordinate n j X i).trans (hsmall i hi)
      · simpa only [norm_zero] using hr
    have hm:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmask 2)
      (sq_nonneg ‖mask (factorSupport n j f) D‖)
    exact hm.trans_eq (by ring)
  have hg : (∑f∈G,w f)≤67*r^2*mass A:=by
    have ha:=sum_le_sum hf
    have hsub : (∑f∈G,‖mask (factorSupport n j f) D‖^2)≤
        ∑f : FactorIndex n j,‖mask (factorSupport n j f) D‖^2:=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _=>sq_nonneg _)
    rw [←mul_sum] at ha
    have hm:=mul_le_mul_of_nonneg_left (hsub.trans (sum_mask_square n j D)) (sq_nonneg r)
    have hD : mass D=mass A:=selectedDirection_mass n j S A
    rw [hD] at hm
    exact ha.trans (by nlinarith only [hm])
  have he:=sum_sdiff (s₁:=G) (s₂:=univ) (f:=w) (subset_univ G)
  change (∑f : FactorIndex n j,w f)≤_+(∑f∈univ \ G,w f)
  linarith only [hg,he]


lemma badProfile_eq (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (r : ℝ)
    (B : Complement n j S→Vector) :
    badProfile n j S A r B=
      ∑f : FactorIndex n j,if f∈regularFactors n j r (complementL S B) then 0 else
        ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
          ‖mask (factorSupport n j f) (activeProjection n j (complementL S B))‖^2 :=by
  simp only [badProfile,sdiff_eq_filter,sum_filter,ite_not]

lemma badProfile_integrable (n j : ℕ) (β α r : ℝ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    Integrable (badProfile n j S A r) (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  have he : badProfile n j S A r=
      ∑f : FactorIndex n j,({B | f∈regularFactors n j r (complementL S B)}ᶜ).indicator
        (fun B=>‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
          ‖mask (factorSupport n j f) (activeProjection n j (complementL S B))‖^2):=by
    funext B;simp [badProfile_eq,Set.indicator_apply,ite_not]
  rw [he]
  apply integrable_finsetSum'
  intro f _
  apply Integrable.indicator _ (measurableSet_regular_factor n j r (complementL S) f).compl
  exact WilsonHaarCorrectionMoments.integrable_continuous H _
    (continuous_const.mul ((((mask (factorSupport n j f)).continuous.comp
      ((activeProjection n j).continuous.comp (complementL S).continuous)).norm).pow 2))

lemma mean_selectedProfile_local_split {r : ℝ} (hr : 0≤r) (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∫B,selectedProfile n j S A B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      67*r^2*mass A+(∫B,badProfile n j S A r B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  let _:=law_probability H (contDiff_fiberRawCost n j β α S).continuous
  have hi : Integrable (selectedProfile n j S A) (law H):=
    WilsonHaarCorrectionMoments.integrable_continuous H _ (continuous_selectedProfile n j S A)
  have hb:=badProfile_integrable n j β α r S A
  have hm:=integral_mono hi ((integrable_const (67*r^2*mass A)).add hb)
    (fun B=>selectedProfile_local_split hr n j S A B)
  change (∫B,selectedProfile n j S A B ∂law H)≤
    ∫B,(67*r^2*mass A+badProfile n j S A r B) ∂law H at hm
  have hbi : Integrable (badProfile n j S A r) (law H):=hb
  rw [integral_add (integrable_const _) hbi,integral_const,probReal_univ,one_smul] at hm
  exact hm

open WilsonHaarCorrectionMoments

lemma complement_amplitudeField (n j : ℕ) (S : Finset (NoiseIndex n j))
    (B Y : Complement n j S→Vector) :
    complementL S (amplitudeField B Y)=amplitudeField (complementL S B) (complementL S Y) :=by
  funext i
  by_cases hi : i∈S
  · simp [complementL_apply,hi,amplitudeField]
  · simp [complementL_apply,hi,amplitudeField,amplitude]

lemma fiber_hessianProbe_lift (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (B Y Z : Complement n j S→Vector) :
    hessianProbe (fiberRawCost n j β α S) Y Z B=
      hessianProbe (fixedChartCost n j β α 1) (complementL S Y) (complementL S Z) (complementL S B) :=by
  have he : fiberRawCost n j β α S=fixedChartCost n j β α 1 ∘ complementL S:=funext (fiberRawCost_eq_full n j β α S)
  unfold hessianProbe
  rw [he]
  simpa only [Function.comp_def] using hessian_comp_linear_apply _
    ((contDiff_fixedChartCost n j β α 1).of_le (by simp)) (complementL S) B Y Z

def badCorrectionEnergy (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (r : ℝ)
    (c : Fin 3) (B : Complement n j S→Vector) : ℝ:=
  badEnergy n j β α r (complementL S B) (complementL S (axisField c (C c B)))

lemma badCorrectionEnergy_integrable (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (r : ℝ) (c : Fin 3) :
    Integrable (badCorrectionEnergy n j β α S C r c)
      (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  let L:=complementL S
  let Y:=(complementL S).comp ((axisFieldL c).comp (C c))
  change Integrable (fun B=>badEnergy n j β α r (L B) (Y B)) (law H)
  have he : (fun B=>badEnergy n j β α r (L B) (Y B))=
      fun B=>∑f : FactorIndex n j,if f∈regularFactors n j r (L B) then 0 else
        factorEnergyError n j β α f (L B) (Y B):=by
    funext B;exact badEnergy_eq n j β α r (L B) (Y B)
  rw [he]
  apply integrable_finsetSum univ
  intro f _
  have hc : Continuous (fun B : Complement n j S→Vector=>factorEnergyError n j β α f (L B) (Y B)):=by
    simpa only [Function.comp_def] using
      (continuous_factorEnergyError n j β α f).comp (L.continuous.prodMk Y.continuous)
  have hi : Integrable (fun B=>factorEnergyError n j β α f (L B) (Y B)) (law H):=
    WilsonHaarCorrectionMoments.integrable_continuous H (fun B=>factorEnergyError n j β α f (L B) (Y B)) hc
  have hh:=hi.indicator (measurableSet_regular_factor n j r L f).compl
  apply hh.congr
  filter_upwards [] with B
  by_cases h : f∈regularFactors n j r (L B)
  · simp [h]
  · simp [h]

lemma current_hessianRemainder_local_split (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (c : Fin 3) (B : Complement n j S→Vector) :
    hessianRemainder (fiberRawCost n j β α S) C c B≤
      (201*β*factorFourthBudget*r^2-4/3)*mass (axisField c (C c B))+
        badCorrectionEnergy n j β α S C r c B :=by
  let Y:=axisField c (C c B)
  have hlocal:=cost_hessian_amplitude_local_split n j hα0 hα8 hβ hr hr66 (complementL S B) c
    (fun i=>if h:i∈S then 0 else C c B ⟨i,h⟩)
  rw [←complementL_axis,WilsonCurrentScoreEnergy.Gaussian.complement_mass] at hlocal
  have hbase:=fiber_hessianProbe_lift n j β α S 0 Y Y
  rw [map_zero] at hbase
  have hweighted:=fiber_hessianProbe_lift n j β α S B (weightedAxis C c B) (weightedAxis C c B)
  rw [weightedAxis_eq_amplitudeField,complement_amplitudeField] at hweighted
  unfold hessianRemainder
  simp only [regularizedForm,_root_.add_apply,_root_.smul_apply,smul_eq_mul,massPairL_self]
  change hessianProbe (fiberRawCost n j β α S) (weightedAxis C c B) (weightedAxis C c B) B-
    (hessianProbe (fiberRawCost n j β α S) Y Y 0+(4/3:ℝ)*mass Y)≤_
  change _≤(201*β*factorFourthBudget*r^2-4/3)*mass Y+badEnergy n j β α r (complementL S B) (complementL S Y)
  rw [weightedAxis_eq_amplitudeField,hweighted,hbase]
  change hessianProbe (fixedChartCost n j β α 1) (amplitudeField (complementL S B) (complementL S Y))
      (amplitudeField (complementL S B) (complementL S Y)) (complementL S B)-
    (hessianProbe (fixedChartCost n j β α 1) (complementL S Y) (complementL S Y) 0+(4/3:ℝ)*mass Y)≤_
  nlinarith only [hlocal]


lemma mean_hessianRemainder_local_split (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (c : Fin 3) :
    (∫B,hessianRemainder (fiberRawCost n j β α S) C c B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (201*β*factorFourthBudget*r^2-4/3)*(∫B,mass (axisField c (C c B))
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      (∫B,badCorrectionEnergy n j β α S C r c B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  have hH:=contDiff_fiberRawCost n j β α S
  have hR:=WilsonHaarCorrectionMoments.integrable_continuous H _ (smooth_hessianRemainder H hH C c).continuous
  have hm : Integrable (fun B=>mass (axisField c (C c B))) (law H):=by
    apply WilsonHaarCorrectionMoments.integrable_continuous H
    unfold mass
    exact continuous_finsetSum _ (fun i _=>((((continuous_apply i).comp (axisFieldL c).continuous).comp (C c).continuous).norm).pow 2)
  have hb:=badCorrectionEnergy_integrable n j β α S C r c
  have hh:=integral_mono hR ((hm.const_mul _).add hb)
    (fun B=>current_hessianRemainder_local_split n j hα0 hα8 hβ hr hr66 S C c B)
  change _≤∫B,((201*β*factorFourthBudget*r^2-4/3)*mass (axisField c (C c B))+
    badCorrectionEnergy n j β α S C r c B) ∂law H at hh
  rw [integral_add (hm.const_mul _) hb,integral_const_mul] at hh
  exact hh

def momentBudget (u : ℝ) : ℝ:=currentMomentBudget+
  (40401/4:ℝ)*u*factorFourthBudget*factorThirdBudget^2*twoLayerBudget

lemma momentBudget_nonneg {u : ℝ} (hu : 0≤u) : 0≤momentBudget u:=by
  unfold momentBudget currentMomentBudget haarGeometryBudget
  positivity [factorFourthBudget_pos,factorThirdBudget_pos,twoLayerBudget_pos]

lemma momentBudget_mono {u v : ℝ} (huv : u≤v) : momentBudget u≤momentBudget v:=by
  have hh:=mul_le_mul_of_nonneg_right huv
    (by positivity [factorFourthBudget_pos,factorThirdBudget_pos,twoLayerBudget_pos] :
      0≤(40401/4:ℝ)*factorFourthBudget*factorThirdBudget^2*twoLayerBudget)
  unfold momentBudget
  nlinarith only [hh]

lemma current_colour_regional_moment {α β r : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (c : Fin 3) (hzero : ∀b,C c (axisField c b)=0) :
    (∫B,(colourCorrection (fiberRawCost n j β α S) C c B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (∫B,badCorrectionEnergy n j β α S C r c B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
        β*momentBudget (β*r^2)*(∫B,selectedProfile n j S A B
          ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  let mu:=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0
  have hm : Integrable (fun B=>mass (axisField c (C c B))) mu:=by
    apply WilsonHaarCorrectionMoments.integrable_continuous H
    unfold mass
    exact continuous_finsetSum _ (fun i _=>((((continuous_apply i).comp (axisFieldL c).continuous).comp (C c).continuous).norm).pow 2)
  have hp : Integrable (selectedProfile n j S A) mu:=
    WilsonHaarCorrectionMoments.integrable_continuous H _ (continuous_selectedProfile n j S A)
  have hbound:=integral_mono hm (hp.const_mul ((201/4:ℝ)*β*factorThirdBudget^2*twoLayerBudget))
    (fun B=>current_correction_mass_profile hα hα8 hβ n j S hS A C hsolve c B)
  change (∫B,mass (axisField c (C c B)) ∂mu)≤
    ∫B,((201/4:ℝ)*β*factorThirdBudget^2*twoLayerBudget)*selectedProfile n j S A B ∂mu at hbound
  rw [integral_const_mul] at hbound
  have hnonneg : 0≤∫B,mass (axisField c (C c B)) ∂mu:=integral_nonneg (fun B=>by unfold mass;exact sum_nonneg (fun i _=>sq_nonneg _))
  have hR:=mean_hessianRemainder_local_split n j (by linarith : 0≤α) hα8 hβ hr hr66 S C c
  have hU:=current_colour_moment_profile hα hα8 hβ n j S hS A C hsolve c hzero
  have hpay:=mul_le_mul_of_nonneg_left hbound
    (by positivity [factorFourthBudget_pos] : 0≤201*β*factorFourthBudget*r^2)
  unfold momentBudget
  dsimp only [mu] at hbound hnonneg hpay
  nlinarith only [hU,hR,hpay,hnonneg]

lemma current_joint_regional_moment {α β r : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      3*(∑c : Fin 3,∫B,badCorrectionEnergy n j β α S C r c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      9*β*momentBudget (β*r^2)*(∫B,selectedProfile n j S A B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  have hcol:=sum_le_sum (s:=univ) (fun c _=>
    current_colour_regional_moment hα hα8 hβ hr hr66 n j S hS A C hsolve c (hzero c))
  have hj:=joint_colour_bound (fiberRawCost n j β α S) (contDiff_fiberRawCost n j β α S) C
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hcol
  rw [law_fiberRawCost] at hj
  norm_num only [Nat.cast_ofNat] at hcol
  nlinarith only [hcol,hj]


lemma current_joint_local_moment {α β r : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      603*β*r^2*momentBudget (β*r^2)*mass A+
      9*β*momentBudget (β*r^2)*(∫B,badProfile n j S A r B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      3*(∑c : Fin 3,∫B,badCorrectionEnergy n j β α S C r c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  have hP:=mean_selectedProfile_local_split hr n j β α S A
  have hU:=current_joint_regional_moment hα hα8 hβ hr hr66 n j S hS A C hsolve hzero
  have hm:=mul_le_mul_of_nonneg_left hP
    (by positivity [momentBudget_nonneg (mul_nonneg (by linarith : 0≤β) (sq_nonneg r))] :
      0≤9*β*momentBudget (β*r^2))
  nlinarith only [hU,hm]

def thermalMomentBudget (p : ℝ) : ℝ:=1206*p^2*momentBudget (2*p^2)

lemma current_joint_thermal_moment {α β b p : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b) (hp : 0≤p)
    (hfloor : (66*p)^2≤b) (hwindow : β≤2*b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      thermalMomentBudget p*mass A+
      9*β*momentBudget (2*p^2)*(∫B,badProfile n j S A (p/Real.sqrt b) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      3*(∑c : Fin 3,∫B,badCorrectionEnergy n j β α S C (p/Real.sqrt b) c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let r:=p/Real.sqrt b
  have hr : 0≤r:=div_nonneg hp (Real.sqrt_nonneg b)
  have hr66 : r≤1/66:=thermal_radius_le hb hp hfloor
  have hsq : r^2=p^2/b:=by dsimp [r];rw [div_pow,Real.sq_sqrt hb.le]
  have hu : β*r^2≤2*p^2:=by
    have hh:=mul_le_mul_of_nonneg_right hwindow (sq_nonneg r)
    rw [hsq] at hh
    have he : 2*b*(p^2/b)=2*p^2:=by field_simp [hb.ne']
    rw [hsq]
    rwa [he] at hh
  have hu0 : 0≤β*r^2:=mul_nonneg (by linarith) (sq_nonneg r)
  have hM:=momentBudget_mono hu
  have hM0:=momentBudget_nonneg hu0
  have hp0 : 0≤2*p^2:=by positivity
  have hgood:=mul_le_mul hu hM hM0 hp0
  have hgood':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgood (by norm_num : (0:ℝ)≤603))
    (by unfold mass;exact sum_nonneg (fun i _=>sq_nonneg _) : 0≤mass A)
  let mu:=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0
  have hbad : 0≤∫B,badProfile n j S A r B ∂mu:=integral_nonneg (fun B=>badProfile_nonneg n j S A r B)
  have hbad':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM
    (by linarith : (0:ℝ)≤9*β)) hbad
  have hU:=current_joint_local_moment hα hα8 hβ hr hr66 n j S hS A C hsolve hzero
  unfold thermalMomentBudget
  dsimp only [mu] at hbad'
  dsimp only [r] at hU hgood' hbad'
  nlinarith only [hU,hgood',hbad']


lemma badProfile_zero_of_collar (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (r : ℝ)
    (B : Complement n j S→Vector) (hB : ∀i∈collar n j S,‖complementL S B i‖≤r) :
    badProfile n j S A r B=0 :=by
  unfold badProfile
  apply sum_eq_zero
  intro f hf
  have hnot : f∉regularFactors n j r (complementL S B):=(mem_sdiff.mp hf).2
  have htouch : f∉touching n j S:=by
    intro ht
    apply hnot
    exact mem_filter.mpr ⟨mem_univ _,fun i hi=>hB i (factor_subset_collar n j S f ht hi)⟩
  rw [masked_selectedDirection_zero n j S A f htouch,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul]

/-- One mean-preserving quadratic normal form works at every admissible thermal width. -/
theorem exists_current_thermal_correction {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀k B c,regularizedForm (fiberRawCost n j β α S)
        (axisField k (C k B)) (axisField k c)=
          -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)) ∧
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0+
        quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 ∧
      (∫B,(compensatedScore n j β α S A 0+quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 ∧
      (∀ b p : ℝ,0<b→0≤p→(66*p)^2≤b→β≤2*b→
        (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
          ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
          thermalMomentBudget p*mass A+
          9*β*momentBudget (2*p^2)*(∫B,badProfile n j S A (p/Real.sqrt b) B
            ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
          3*(∑c : Fin 3,∫B,badCorrectionEnergy n j β α S C (p/Real.sqrt b) c B
            ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)) :=by
  obtain ⟨C,hzero,hsolve,_hprofile,h0,h1,h2,hmean⟩:=
    exists_profile_bounded_current_normalForm hα hα8 hβ n j S hS A
  refine ⟨C,hzero,hsolve,h0,h1,h2,hmean,?_⟩
  intro b p hb hp hfloor hwindow
  exact current_joint_thermal_moment hα hα8 hβ hb hp hfloor hwindow n j S hS A C hsolve hzero

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentHessianRemainder
