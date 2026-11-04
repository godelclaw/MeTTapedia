/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHaarTraceMoments
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentHessianRemainder

/-!
# Curved-background correction moments under the actual Wilson Haar law

The local Hessian comparison retains its linear contact at arbitrary
retained fields. No identity-background colour symmetry removes it.
All normalized history factors and their finite supports are the actual
Wilson ones. For 0 <= alpha <= 8, beta >= 1 and 0 <= r <= 1/66,

  E U_C^2 <= 3 sum_c [E Q_V(Y_c,Y_c)
    + (268 beta F4 r + 208 exp(4 pi)) E mass(Y_c)
    + E Bad_c + 2 HS_c^2].

Here Q_V is the actual full joint Hessian at zero noise and retained V;
no positivity or identity-reference comparison is assumed. The original
conditional law freezes arbitrary selected coordinates and integrates
every complementary Haar coordinate, finer history and normalizer.
The signed bad energy is the sum of the same Hessian errors over factors
whose own support exceeds r; its integrability is proved. No global
regular-chart conditioning occurs. All coefficient trace contacts remain.

The numerical coefficients precede volume, finite history depth, retained
fields, selected coordinates and linear correction coefficients. At
r = p/sqrt(b), b >= (66 p)^2, beta <= 2 b, the regular coefficient is at
most 536 F4 p sqrt(beta). The correction has zero actual Haar mean;
the original score need not. Common raw beta and alpha are retained.

The curved coefficient solve and its spatial norms, the base-form comparison,
coefficient and bad-energy expectations, fresh source ratios and connected
bad-region interfaces remain obligations. Root-chart bad sectors are not
identified with physical bad plaquettes. This bound alone supplies no
positive signed reserve, repeatable nonlinear step or entrance theorem.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvedCorrectionMoments
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedPaths SU2WilsonAveragedKernel SU2WilsonAveragedNormalizer
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedClassical SU2WilsonAveragedSmallFieldVariance
open WilsonBoundaryScoreForcing WilsonCurrentScoreForcing WilsonCurrentScoreEnergy
open WilsonCurrentScoreRemainder WilsonCurrentScoreNormalForm WilsonCurrentHessianRemainder
open WilsonHaarCompensation WilsonHaarCorrectionMoments WilsonHaarTraceMoments
open SU2WilsonAveragedRegional SU2WilsonAveragedLaplace
open WilsonConditionalThird WilsonConditionalCenter
open SU2WilsonJets Mettapedia.Analysis.DirectionalTaylor
open Mettapedia.ProbabilityTheory.LocalConvexity Mettapedia.ProbabilityTheory.LogConcave

lemma factor_third_uniform (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (hmean : ∀l,(1/2:ℝ)≤‖mean (rootedChart n V B) l‖) (f : FactorIndex n 0) :
    ‖iteratedFDeriv ℝ 3 (logFactor n β α V f) B‖≤β*factorFourthBudget :=by
  have hβ0 : 0≤β:=by linarith
  cases f with
  | inl p=>
    have he : logFactor n β α V (.inl p)=β • (logFactor n 1 α V (.inl p)):=by
      funext Y
      simp only [logFactor,factorValue,Pi.smul_apply,smul_eq_mul,one_mul]
    rw [he,iteratedFDeriv_const_smul_apply ((analytic_logFactor n 1 α V (.inl p)).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ0]
    have hb:=finePlaquetteMark_jet_bound n V B hB p 3 (by decide)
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
      (contDiff_mean_rootedChart n V l) (by simp : (3:ℕ∞ω)≤ω) B
      (fun i hi=>kernel_fourth_budget hs (V l) _ (hmean l) (norm_mean_le _ l) i (hi.trans (by norm_num)))
      (fun i _ _=>rooted_mean_jet_bound n V B hB l i)
    change ‖iteratedFDeriv ℝ 3 (logFactor n β α V (.inr l)) B‖≤_ at hh
    apply hh.trans
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      one_mul,pow_succ,pow_zero]
    unfold factorFourthBudget
    have hs8:=mul_le_mul_of_nonneg_right hα8 hβ0
    have he:=mul_nonneg (by linarith only [hβ,hs8] : 0≤9*β-(α*β+1)) kernelFourthBudget_pos.le
    nlinarith only [he,hβ0,mul_nonneg hβ0 kernelFourthBudget_pos.le]


lemma new_kernel_third_uniform (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (X : HistoryTangent n 1) (hX : ∀i,‖X i‖≤(1/66:ℝ))
    (l : Link 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 3 (fun B : HistoryTangent n 1=>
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
  have hb:=factor_third_uniform (doubleIndex n) hα0 hα8 hβ R (topL n 1 X)
    (fun i=>(htop i).trans (by norm_num)) (fun e=>rooted_mean_half _ R _ htop e) (.inr l)
  have hbase:=norm_jet_comp_linear_le (logFactor (doubleIndex n) β α R (.inr l))
    (analytic_logFactor _ _ _ _ _) (topL n 1) (norm_topL_le n 1) X 3
  have hpair:=inner_jet_at v M X (by norm_num) (by norm_num) hv hM 3
  have hconst:=inner_jet_at w M X (by norm_num) (by norm_num) hw hM 3
  let f : HistoryTangent n 1→ℝ:=(logFactor (doubleIndex n) β α R (.inr l))∘topL n 1
  let d : HistoryTangent n 1→ℝ:=fun B=>⟪v B,M B⟫_ℝ-⟪w B,M B⟫_ℝ
  have hd : ContDiff ℝ ω d:= (hv.1.inner ℝ hM.1).sub (hw.1.inner ℝ hM.1)
  have hfn : ContDiff ℝ ω f:= (analytic_logFactor _ _ _ _ _).comp (topL n 1).contDiff
  have he : (fun B : HistoryTangent n 1=>kernelFactor n (α*β) 1 V (.inr l) (fun i=>expChart (B i)))=
      f-(α*β) • d :=by
    funext B
    exact relativeKernelCost_change_retained (α*β) (M B) (rootedChart n V (olderL n 0 B) l) (R l)
  rw [he]
  rw [iteratedFDeriv_sub_apply (i:=3) (f:=f) (g:=(α*β) • d)
    (hfn.of_le (by simp)).contDiffAt
    (((contDiff_const : ContDiff ℝ ω (fun _ : HistoryTangent n 1=>(α*β))).smul hd).of_le (by simp)).contDiffAt]
  rw [iteratedFDeriv_const_smul_apply (hd.of_le (by simp)).contDiffAt]
  have hD : ‖iteratedFDeriv ℝ 3 d X‖≤7857 :=by
    change ‖iteratedFDeriv ℝ 3 ((fun B=>⟪v B,M B⟫_ℝ)-(fun B=>⟪w B,M B⟫_ℝ)) X‖≤7857
    rw [iteratedFDeriv_sub_apply (i:=3) ((hv.1.inner ℝ hM.1).of_le (by simp)).contDiffAt
      ((hw.1.inner ℝ hM.1).of_le (by simp)).contDiffAt]
    have ht:=norm_sub_le (iteratedFDeriv ℝ 3 (fun B=>⟪v B,M B⟫_ℝ) X)
      (iteratedFDeriv ℝ 3 (fun B=>⟪w B,M B⟫_ℝ) X)
    norm_num at hpair hconst
    linarith only [ht,hpair,hconst]
  have hn:=norm_sub_le (iteratedFDeriv ℝ 3 f X) ((α*β) • iteratedFDeriv ℝ 3 d X)
  have hβ0 : 0≤β:=by linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα0 hβ0)] at hn
  have hs:=mul_le_mul_of_nonneg_right hα8 hβ0
  have hp:=mul_le_mul_of_nonneg_left hD (mul_nonneg hα0 hβ0)
  have hBudget : 62856≤factorFourthBudget:=by
    unfold factorFourthBudget
    nlinarith only [kernelFourthBudget_pos]
  have hb0 : ‖iteratedFDeriv ℝ 3 f X‖≤β*factorFourthBudget:=hbase.trans hb
  nlinarith only [hn,hb0,hp,hs,hβ0,mul_nonneg hβ0 (sub_nonneg.mpr hBudget)]


/-- A genuine normalized factor has a depth-independent third jet on the root chart. -/
lemma chartFactor_third_uniform (n : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) :
    ∀j (V : Field n) (X : HistoryTangent n j) (_hX : ∀i,‖X i‖≤(1/66:ℝ)) (f : FactorIndex n j),
    ‖iteratedFDeriv ℝ 3 (chartFactor n j β α V f) X‖≤2*β*factorFourthBudget :=by
  intro j
  induction j with
  | zero=>
    intro V X hX f
    have hb:=factor_third_uniform n hα0 hα8 hβ V X (fun i=>(hX i).trans (by norm_num))
      (fun e=>rooted_mean_half n V X hX e) f
    exact hb.trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorFourthBudget_pos.le])
  | succ j ih=>
    intro V X hX f
    cases f with
    | inl p=>
      rw [fine_factor_top]
      have hc:=norm_jet_comp_linear_le (logFactor (scaleIndex n (j+1)) β α (referenceFamily n V (j+1)) (.inl p))
        (analytic_logFactor _ _ _ _ _) (topL n (j+1)) (norm_topL_le n (j+1)) X 3
      have hx:=proj_chart_small (topL n (j+1)) (norm_topL_le n (j+1)) X hX
      have hb:=factor_third_uniform _ hα0 hα8 hβ (referenceFamily n V (j+1)) (topL n (j+1) X)
        (fun i=>(hx i).trans (by norm_num)) (fun e=>rooted_mean_half _ _ _ hx e) (.inl p)
      exact (hc.trans hb).trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorFourthBudget_pos.le])
    | inr k=>cases k with
      | inl k=>
        rw [older_kernel_factor]
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor n j β α V (.inr k))
          (olderL n j) (norm_olderL_le n j) X 3).trans
          (ih V (olderL n j X) (proj_chart_small (olderL n j) (norm_olderL_le n j) X hX) (.inr k))
      | inr l=>
        rw [new_kernel_pair]
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor_one _ β α _ (.inr (.inr l)))
          (lastPairL n j) (norm_lastPairL_le n j) X 3).trans
          (new_kernel_third_uniform _ hα0 hα8 hβ _ _ (proj_chart_small (lastPairL n j) (norm_lastPairL_le n j) X hX) l)


/-- Only the support of this factor enters the cubic contact. -/
lemma factor_third_mixed (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (V : Field n)
    (f : FactorIndex n j) (X B Y : HistoryTangent n j)
    (hX : ∀i∈factorSupport n j f,‖X i‖≤(1/66:ℝ)) :
    |iteratedFDeriv ℝ 3 (chartFactor n j β α V f) X ![B,Y,Y]|≤
      (2*β*factorFourthBudget)*‖mask (factorSupport n j f) B‖*‖mask (factorSupport n j f) Y‖^2 :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α V f
  have hf:=analytic_chartFactor n j β α V f
  have hd:=P.iteratedFDeriv_comp_right hf X (by simp : (3:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 3 (F ∘ P) X=_ at hd
  rw [←chartFactor_project n j β α V f] at hd
  change |iteratedFDeriv ℝ 3 F X ![B,Y,Y]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 3 F (P X)).le_opNorm (fun i : Fin 3=>P (![B,Y,Y] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at hh
  have hb:=chartFactor_third_uniform n hα0 hα8 hβ j V (P X) (masked_chart_small n j _ X hX) f
  have hm:=mul_le_mul_of_nonneg_right hb
    (by positivity : 0≤‖P B‖*‖P Y‖*‖P Y‖)
  exact hh.trans (by nlinarith only [hm])

/-- Curved retained fields keep a linear, rather than quadratic, local displacement error. -/
lemma factor_hessian_difference (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (V : Field n)
    (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀i∈factorSupport n j f,‖B i‖≤(1/66:ℝ)) :
    |hessianProbe (chartFactor n j β α V f) Y Y B-
      hessianProbe (chartFactor n j β α V f) Y Y 0|≤
      (2*β*factorFourthBudget)*‖mask (factorSupport n j f) B‖*‖mask (factorSupport n j f) Y‖^2 :=by
  let F:=chartFactor n j β α V f
  let g:=hessianProbe F Y Y
  have hF:=analytic_chartFactor n j β α V f
  have hg:=hessianProbe_smooth F hF Y Y
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ=>g (t • B)) (fderiv ℝ g (t • B) B) t:=by
    simpa only [one_smul,Function.comp_def,id_eq] using
      ((hg.differentiable (by simp) (t • B)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const B))
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖fderiv ℝ g (t • B) B‖≤
        (2*β*factorFourthBudget)*‖mask (factorSupport n j f) B‖*‖mask (factorSupport n j f) Y‖^2 :=by
    have he:=hessianProbe_jet F hF Y Y (t • B) 1 ![B]
    have hv : Fin.snoc (Fin.snoc ![B] Y) Y=![B,Y,Y]:=by ext i;fin_cases i <;> rfl
    simp only [iteratedFDeriv_one_apply,hv,Matrix.cons_val_zero] at he
    change |fderiv ℝ (hessianProbe F Y Y) (t • B) B|≤_
    rw [he]
    apply factor_third_mixed n j hα0 hα8 hβ V f (t • B) B Y
    intro i hi
    change ‖t • B i‖≤(1/66:ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg (B i))).trans
      (by simpa only [one_mul] using hB i hi)
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hd t).hasDerivWithinAt) hb
  simpa only [one_smul,zero_smul,Real.norm_eq_abs] using hh

lemma factor_second_at_zero (n j : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (V : Field n)
    (f : FactorIndex n j) (Y Z : HistoryTangent n j) :
    |hessianProbe (chartFactor n j β α V f) Y Z 0|≤
      (2*β*factorFourthBudget)*‖mask (factorSupport n j f) Y‖*‖mask (factorSupport n j f) Z‖ :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α V f
  have hf:=analytic_chartFactor n j β α V f
  have hd:=P.iteratedFDeriv_comp_right hf 0 (by simp : (2:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 2 (F ∘ P) 0=_ at hd
  rw [←chartFactor_project n j β α V f,map_zero] at hd
  have he : hessianProbe F Y Z 0=iteratedFDeriv ℝ 2 F 0 ![Y,Z]:=by
    simp [hessianProbe,iteratedFDeriv_two_apply]
  change |hessianProbe F Y Z 0|≤_
  rw [he,hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 2 F 0).le_opNorm (fun i : Fin 2=>P (![Y,Z] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hb:=chartFactor_second_bound n hα0 hα8 hβ j V 0 (by simp) f
  have hm:=mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg (P Y)) (norm_nonneg (P Z)))
  exact hh.trans (by nlinarith only [hm])

lemma factor_amplitude_at_zero (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (V : Field n)
    (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀i∈factorSupport n j f,‖B i‖≤r) :
    |hessianProbe (chartFactor n j β α V f) (amplitudeField B Y) (amplitudeField B Y) 0-
      hessianProbe (chartFactor n j β α V f) Y Y 0|≤
      (4/3:ℝ)*β*factorFourthBudget*r^2*‖mask (factorSupport n j f) Y‖^2 :=by
  let W:=amplitudeField B Y
  let P:=mask (factorSupport n j f)
  let Q:=fderiv ℝ (fderiv ℝ (chartFactor n j β α V f)) 0
  have he : Q W W-Q Y Y=Q (W-Y) W+Q Y (W-Y):=by simp only [map_sub,_root_.sub_apply];ring
  change |Q W W-Q Y Y|≤_
  rw [he]
  have hb1:=factor_second_at_zero n j hα0 hα8 hβ V f (W-Y) W
  have hb2:=factor_second_at_zero n j hα0 hα8 hβ V f Y (W-Y)
  have hsub : ‖P (W-Y)‖≤(r^2/3)*‖P Y‖:=amplitudeField_mask_sub B Y _ hB
  have hV : ‖P W‖≤‖P Y‖:=amplitudeField_mask B Y _
  have hm1:=mul_le_mul hsub hV (norm_nonneg (P W)) (by positivity : 0≤(r^2/3)*‖P Y‖)
  have hm1':=mul_le_mul_of_nonneg_left hm1 (by positivity [factorFourthBudget_pos] : 0≤2*β*factorFourthBudget)
  have hm2:=mul_le_mul_of_nonneg_left hsub (by positivity [factorFourthBudget_pos] : 0≤(2*β*factorFourthBudget)*‖P Y‖)
  have hab:=abs_add_le (Q (W-Y) W) (Q Y (W-Y))
  change |Q (W-Y) W|≤_ at hb1
  change |Q Y (W-Y)|≤_ at hb2
  nlinarith only [hab,hb1,hb2,hm1',hm2]



/-- The full local Hessian error; no cubic contact is subtracted. -/
def energyError (n j : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n j)
    (B Y : HistoryTangent n j) : ℝ:=
  hessianProbe (chartFactor n j β α V f) (amplitudeField B Y) (amplitudeField B Y) B-
    hessianProbe (chartFactor n j β α V f) Y Y 0

lemma energyError_regular (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (V : Field n) (f : FactorIndex n j) (B Y : HistoryTangent n j)
    (hB : ∀i∈factorSupport n j f,‖B i‖≤r) :
    |energyError n j β α V f B Y|≤
      4*β*factorFourthBudget*r*‖mask (factorSupport n j f) Y‖^2 :=by
  let P:=mask (factorSupport n j f)
  let W:=amplitudeField B Y
  let F:=chartFactor n j β α V f
  have hmask : ‖P B‖≤r:=by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    rw [mask_apply]
    split_ifs with hi
    · exact hB i hi
    · simpa only [norm_zero] using hr
  have hW : ‖P W‖≤‖P Y‖:=amplitudeField_mask B Y _
  have hdiff:=factor_hessian_difference n j hα0 hα8 hβ V f B W (fun i hi=>(hB i hi).trans hr66)
  have hm:=mul_le_mul hmask (pow_le_pow_left₀ (norm_nonneg _) hW 2) (sq_nonneg _) hr
  have hm':=mul_le_mul_of_nonneg_left hm (by positivity [factorFourthBudget_pos] : 0≤2*β*factorFourthBudget)
  have hamp:=factor_amplitude_at_zero n j hα0 hα8 hβ V f B Y hB
  have hh:=abs_sub_le (hessianProbe F W W B) (hessianProbe F W W 0) (hessianProbe F Y Y 0)
  have hr1 : r≤1:=hr66.trans (by norm_num)
  have hr2 : r^2≤r:=by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have hpos : 0≤β*factorFourthBudget*‖P Y‖^2:=by positivity [factorFourthBudget_pos]
  have hpow:=mul_le_mul_of_nonneg_left hr2 hpos
  have hlin:=mul_nonneg hr hpos
  change |hessianProbe F W W B-hessianProbe F Y Y 0|≤_
  nlinarith only [hh,hdiff,hm',hamp,hpow,hlin]

/-- The signed bad-factor term stays under the full law. -/
def badEnergy (n j : ℕ) (β α r : ℝ) (V : Field n) (B Y : HistoryTangent n j) : ℝ:=
  ∑f∈univ \ regularFactors n j r B,energyError n j β α V f B Y

lemma hessian_sum_factors (n j : ℕ) (β α : ℝ) (V : Field n) (Y : HistoryTangent n j) :
    hessianProbe (fixedChartCost n j β α V) Y Y=
      fun B=>∑f : FactorIndex n j,hessianProbe (chartFactor n j β α V f) Y Y B :=by
  have he : fixedChartCost n j β α V=fun B=>∑f : FactorIndex n j,chartFactor n j β α V f B:=by
    funext B;exact fixedCost_eq_sum_factorValue n j β α V (fun i=>expChart (B i))
  funext B
  unfold hessianProbe
  rw [he,hessian_sum _ (fun f=>(analytic_chartFactor n j β α V f).of_le (by simp))]

lemma energyError_sum (n j : ℕ) (β α : ℝ) (V : Field n) (B Y : HistoryTangent n j) :
    hessianProbe (fixedChartCost n j β α V) (amplitudeField B Y) (amplitudeField B Y) B-
      hessianProbe (fixedChartCost n j β α V) Y Y 0=
      ∑f : FactorIndex n j,energyError n j β α V f B Y :=by
  simp only [energyError,sum_sub_distrib,hessian_sum_factors]

/-- A volume- and depth-independent regular coefficient, with all bad factors retained. -/
theorem hessian_local_split (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (V : Field n) (B Y : HistoryTangent n j) :
    hessianProbe (fixedChartCost n j β α V) (amplitudeField B Y) (amplitudeField B Y) B-
      hessianProbe (fixedChartCost n j β α V) Y Y 0≤
      268*β*factorFourthBudget*r*mass Y+badEnergy n j β α r V B Y :=by
  let G:=regularFactors n j r B
  have hfact (f : FactorIndex n j) (hf : f∈G) :
      energyError n j β α V f B Y≤4*β*factorFourthBudget*r*‖mask (factorSupport n j f) Y‖^2:=by
    exact (le_abs_self _).trans (energyError_regular n j hα0 hα8 hβ hr hr66 V f B Y (mem_filter.mp hf).2)
  have hg : (∑f∈G,energyError n j β α V f B Y)≤268*β*factorFourthBudget*r*mass Y:=by
    have ha:=sum_le_sum hfact
    have he : (∑f∈G,4*β*factorFourthBudget*r*‖mask (factorSupport n j f) Y‖^2)≤
        4*β*factorFourthBudget*r*(∑f : FactorIndex n j,‖mask (factorSupport n j f) Y‖^2):=by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _=>sq_nonneg _))
        (by positivity [factorFourthBudget_pos])
    have hm:=mul_le_mul_of_nonneg_left (sum_mask_square n j Y)
      (by positivity [factorFourthBudget_pos] : 0≤4*β*factorFourthBudget*r)
    exact ha.trans (he.trans (by nlinarith only [hm]))
  rw [energyError_sum]
  have he:=sum_sdiff (s₁:=G) (s₂:=univ) (f:=fun f=>energyError n j β α V f B Y) (subset_univ G)
  change _≤_+∑f∈univ \ G,energyError n j β α V f B Y
  linarith only [hg,he]

lemma continuous_energyError (n j : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n j) :
    Continuous (fun p : HistoryTangent n j×HistoryTangent n j=>energyError n j β α V f p.1 p.2) :=by
  simp only [energyError,hessianProbe]
  have hF:=analytic_chartFactor n j β α V f
  have hD:=((hF.fderiv_right (m:=ω) (by simp)).fderiv_right (m:=ω) (by simp)).continuous
  have hW:=continuous_amplitudeField (ι:=NoiseIndex n j)
  exact (((hD.comp continuous_fst).clm_apply hW).clm_apply hW).sub
    ((continuous_const.clm_apply continuous_snd).clm_apply continuous_snd)

lemma badEnergy_eq (n j : ℕ) (β α r : ℝ) (V : Field n) (B Y : HistoryTangent n j) :
    badEnergy n j β α r V B Y=
      ∑f : FactorIndex n j,if f∈regularFactors n j r B then 0 else energyError n j β α V f B Y :=by
  simp only [badEnergy,sdiff_eq_filter,sum_filter,ite_not]

lemma measurableSet_regular {I : Type*} [Fintype I]
    (n j : ℕ) (r : ℝ) (X : (I→Vector)→HistoryTangent n j) (hX : Continuous X) (f : FactorIndex n j) :
    MeasurableSet {B | f∈regularFactors n j r (X B)} :=by
  have he : {B | f∈regularFactors n j r (X B)}=
      {B | ∀i∈factorSupport n j f,‖X B i‖≤r}:=by ext B;simp [regularFactors]
  rw [he]
  simpa only [Set.ofPred_forall,Function.comp_def] using
    (isClosed_iInter (fun i=>isClosed_iInter (fun _ : i∈factorSupport n j f=>
      isClosed_le (((continuous_apply i).comp hX).norm) (continuous_const (y:=r))))).measurableSet

lemma badEnergy_integrable {I : Type*} [Fintype I]
    (n j : ℕ) (β α r : ℝ) (V : Field n) (H : (I→Vector)→ℝ)
    (X Y : (I→Vector)→HistoryTangent n j) (hX : Continuous X) (hY : Continuous Y) :
    Integrable (fun B=>badEnergy n j β α r V (X B) (Y B)) (law H) :=by
  simp_rw [badEnergy_eq]
  apply integrable_finsetSum univ
  intro f _
  have hc : Continuous (fun B : I→Vector=>energyError n j β α V f (X B) (Y B)):=by
    simpa only [Function.comp_def] using (continuous_energyError n j β α V f).comp (hX.prodMk hY)
  have hi:=WilsonHaarCorrectionMoments.integrable_continuous H _ hc
  have hh:=hi.indicator (measurableSet_regular n j r X hX f).compl
  apply hh.congr
  filter_upwards [] with B
  by_cases h : f∈regularFactors n j r (X B)
  · simp [h]
  · simp [h]


/-- The actual complementary Haar cost at an arbitrary selected and retained field. -/
def fiberCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector) (B : Complement n j S→Vector) : ℝ:=
  fixedChartCost n j β α V (joinSelectedLinear S (a,B))

lemma smooth_fiberCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector) : ContDiff ℝ ω (fiberCost n j β α V S a):=
  (contDiff_fixedChartCost n j β α V).comp
    ((joinSelectedLinear S).contDiff.comp (contDiff_const.prodMk contDiff_id))

lemma fiber_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector) :
    IsProbabilityMeasure (law (fiberCost n j β α V S a)):=
  law_probability _ (smooth_fiberCost n j β α V S a).continuous

lemma joinSelected_affine (n j : ℕ) (S : Finset (NoiseIndex n j))
    (a : S→Vector) (B : Complement n j S→Vector) :
    joinSelectedLinear S (a,B)=complementL S B+joinSelectedLinear S (a,0) :=by
  have he : (a,B)=(0,B)+(a,0):=by ext <;> simp
  rw [he,map_add]
  rfl

lemma fiber_hessian_lift (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector) (B Y Z : Complement n j S→Vector) :
    hessianProbe (fiberCost n j β α V S a) Y Z B=
      hessianProbe (fixedChartCost n j β α V) (complementL S Y) (complementL S Z)
        (joinSelectedLinear S (a,B)) :=by
  have he : fiberCost n j β α V S a=
      fun B=>fixedChartCost n j β α V (complementL S B+joinSelectedLinear S (a,0)):=by
    funext B;rw [fiberCost,joinSelected_affine]
  unfold hessianProbe
  rw [he,joinSelected_affine n j S a B]
  exact hessian_comp_affine_apply_on_open _ (complementL S) (joinSelectedLinear S (a,0))
    isOpen_univ ((contDiff_fixedChartCost n j β α V).of_le (by simp)).contDiffOn B Y Z (mem_univ _)

lemma selected_amplitude_lift (n j : ℕ) (S : Finset (NoiseIndex n j))
    (a : S→Vector) (B Y : Complement n j S→Vector) :
    complementL S (amplitudeField B Y)=
      amplitudeField (joinSelectedLinear S (a,B)) (complementL S Y) :=by
  funext i
  by_cases hi : i∈S
  · simp [complementL_apply,hi,amplitudeField]
  · simp [complementL_apply,hi,amplitudeField,amplitude,joinSelectedLinear,
      MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply]

/-- The zero-noise Hessian at the actual retained field. Positivity is not assumed. -/
def baseEnergy (n j : ℕ) (β α : ℝ) (V : Field n) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (c : Fin 3) (B : Complement n j S→Vector) : ℝ:=
  hessianProbe (fixedChartCost n j β α V) (complementL S (axisField c (C c B)))
    (complementL S (axisField c (C c B))) 0

def badCorrectionEnergy (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (r : ℝ) (c : Fin 3) (B : Complement n j S→Vector) : ℝ:=
  badEnergy n j β α r V (joinSelectedLinear S (a,B)) (complementL S (axisField c (C c B)))

lemma baseEnergy_integrable (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (c : Fin 3) :
    Integrable (baseEnergy n j β α V S C c) (law (fiberCost n j β α V S a)) :=by
  let Y:=(complementL S).comp ((axisFieldL c).comp (C c))
  apply WilsonHaarCorrectionMoments.integrable_continuous
  exact (continuous_const.clm_apply Y.continuous).clm_apply Y.continuous

lemma badCorrectionEnergy_integrable (n j : ℕ) (β α r : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (c : Fin 3) :
    Integrable (badCorrectionEnergy n j β α V S a C r c) (law (fiberCost n j β α V S a)) :=by
  apply badEnergy_integrable
  · exact (joinSelectedLinear S).continuous.comp (continuous_const.prodMk continuous_id)
  · exact (complementL S).continuous.comp ((axisFieldL c).continuous.comp (C c).continuous)

lemma fiber_hessian_local_split (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (V : Field n) (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (c : Fin 3) (B : Complement n j S→Vector) :
    hessianProbe (fiberCost n j β α V S a) (weightedAxis C c B) (weightedAxis C c B) B≤
      baseEnergy n j β α V S C c B+
        268*β*factorFourthBudget*r*mass (axisField c (C c B))+
          badCorrectionEnergy n j β α V S a C r c B :=by
  have hh:=hessian_local_split n j hα0 hα8 hβ hr hr66 V
    (joinSelectedLinear S (a,B)) (complementL S (axisField c (C c B)))
  rw [WilsonCurrentScoreEnergy.Gaussian.complement_mass] at hh
  rw [fiber_hessian_lift,weightedAxis_eq_amplitudeField,selected_amplitude_lift]
  unfold baseEnergy badCorrectionEnergy
  linarith only [hh]

lemma coefficient_mass {I : Type*} [Fintype I] [DecidableEq I]
    (C : Fin 3→(I→Vector)→L[ℝ] (I→ℝ)) (c : Fin 3) (B : I→Vector) :
    mass (axisField c (C c B))=∑i : I,(coefficient C c i B)^2 :=by
  have he : ‖EuclideanSpace.basisFun (Fin 3) ℝ c‖=1:=(EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one c
  simp only [mass,axisField,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
  rfl

/-- All expectations use the full conditional Haar law, including the bad factors.
The retained field, selected coordinates and correction coefficients are arbitrary. -/
theorem colour_second_moment (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (V : Field n) (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (c : Fin 3) :
    let H:=fiberCost n j β α V S a
    (∫B,(colourCorrection H C c B)^2 ∂law H)≤
      (∫B,baseEnergy n j β α V S C c B ∂law H)+
        (268*β*factorFourthBudget*r+208*Real.exp (4*Real.pi))*(∫B,mass (axisField c (C c B)) ∂law H)+
          (∫B,badCorrectionEnergy n j β α V S a C r c B ∂law H)+2*colourHilbertSchmidt C c :=by
  dsimp only
  let H:=fiberCost n j β α V S a
  have hH:=smooth_fiberCost n j β α V S a
  have hv:=(energy_integrable H hH C c).1
  have he:=baseEnergy_integrable n j β α V S a C c
  have hb:=badCorrectionEnergy_integrable n j β α r V S a C c
  have hm : Integrable (fun B=>mass (axisField c (C c B))) (law H):=by
    apply WilsonHaarCorrectionMoments.integrable_continuous
    unfold mass
    exact continuous_finsetSum _ (fun i _=>((((continuous_apply i).comp (axisFieldL c).continuous).comp (C c).continuous).norm).pow 2)
  have hi:=integral_mono hv ((he.add (hm.const_mul _)).add hb)
    (fun B=>fiber_hessian_local_split n j hα0 hα8 hβ hr hr66 V S a C c B)
  change (∫B,fderiv ℝ (fderiv ℝ H) B (weightedAxis C c B) (weightedAxis C c B) ∂law H)≤
    ∫B,(baseEnergy n j β α V S C c B+268*β*factorFourthBudget*r*mass (axisField c (C c B)))+
      badCorrectionEnergy n j β α V S a C r c B ∂law H at hi
  have hs : (∫B,(baseEnergy n j β α V S C c B+268*β*factorFourthBudget*r*mass (axisField c (C c B)))+
      badCorrectionEnergy n j β α V S a C r c B ∂law H)=
    (∫B,baseEnergy n j β α V S C c B+268*β*factorFourthBudget*r*mass (axisField c (C c B)) ∂law H)+
      (∫B,badCorrectionEnergy n j β α V S a C r c B ∂law H):=
    integral_add (he.add (hm.const_mul (268*β*factorFourthBudget*r))) hb
  have hs' : (∫B,baseEnergy n j β α V S C c B+268*β*factorFourthBudget*r*mass (axisField c (C c B)) ∂law H)=
    (∫B,baseEnergy n j β α V S C c B ∂law H)+(∫B,268*β*factorFourthBudget*r*mass (axisField c (C c B)) ∂law H):=
    integral_add he (hm.const_mul (268*β*factorFourthBudget*r))
  rw [hs,hs',integral_const_mul] at hi
  have hh:=colour_second_moment_bound H hH C c
  simp_rw [←coefficient_mass] at hh
  change (∫B,(colourCorrection H C c B)^2 ∂law H)≤_
  linarith only [hi,hh]

/-- The three-colour correction estimate retains every trace and coefficient contact. -/
theorem correction_second_moment (n j : ℕ) {α β r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hr66 : r≤1/66)
    (V : Field n) (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) :
    let H:=fiberCost n j β α V S a
    (∫B,(quadraticCorrection H C B)^2 ∂law H)≤
      3*(∑c : Fin 3,((∫B,baseEnergy n j β α V S C c B ∂law H)+
        (268*β*factorFourthBudget*r+208*Real.exp (4*Real.pi))*(∫B,mass (axisField c (C c B)) ∂law H)+
          (∫B,badCorrectionEnergy n j β α V S a C r c B ∂law H)+2*colourHilbertSchmidt C c)) :=by
  dsimp only
  apply (joint_colour_bound _ (smooth_fiberCost n j β α V S a) C).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum (fun c _=>colour_second_moment n j hα0 hα8 hβ hr hr66 V S a C c)


lemma thermal_linear_error {β b p : ℝ} (hβ : 0≤β) (hb : 0<b) (hp : 0≤p) (hwindow : β≤2*b) :
    268*β*factorFourthBudget*(p/Real.sqrt b)≤536*factorFourthBudget*p*Real.sqrt β :=by
  have hb' : 0<Real.sqrt b:=Real.sqrt_pos.mpr hb
  have hs : Real.sqrt β≤2*Real.sqrt b:=by
    nlinarith only [Real.sq_sqrt hβ,Real.sq_sqrt hb.le,Real.sqrt_nonneg β,Real.sqrt_nonneg b,hwindow]
  have hh : β/Real.sqrt b≤2*Real.sqrt β:=by
    apply (div_le_iff₀ hb').mpr
    have hm:=mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg β)
    nlinarith only [hm,Real.sq_sqrt hβ]
  have hm:=mul_le_mul_of_nonneg_left hh (by positivity [factorFourthBudget_pos] : 0≤268*factorFourthBudget*p)
  calc
    _=268*factorFourthBudget*p*(β/Real.sqrt b):=by ring
    _≤268*factorFourthBudget*p*(2*Real.sqrt β):=hm
    _=536*factorFourthBudget*p*Real.sqrt β:=by ring

/-- Thermal scaling retains the curvature-linear error and all actual-law remainders. -/
theorem correction_thermal_moment {α β b p : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b) (hp : 0≤p)
    (hfloor : (66*p)^2≤b) (hwindow : β≤2*b)
    (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) :
    let H:=fiberCost n j β α V S a
    (∫B,(quadraticCorrection H C B)^2 ∂law H)≤
      3*(∑c : Fin 3,((∫B,baseEnergy n j β α V S C c B ∂law H)+
        (536*factorFourthBudget*p*Real.sqrt β+208*Real.exp (4*Real.pi))*(∫B,mass (axisField c (C c B)) ∂law H)+
          (∫B,badCorrectionEnergy n j β α V S a C (p/Real.sqrt b) c B ∂law H)+2*colourHilbertSchmidt C c)) :=by
  dsimp only
  have hr : 0≤p/Real.sqrt b:=div_nonneg hp (Real.sqrt_nonneg b)
  have hr66 : p/Real.sqrt b≤1/66:=thermal_radius_le hb hp hfloor
  apply (correction_second_moment n j hα0 hα8 hβ hr hr66 V S a C).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro c _
  have hm : 0≤∫B,mass (axisField c (C c B)) ∂law (fiberCost n j β α V S a):=
    integral_nonneg (fun B=>by unfold mass;exact sum_nonneg (fun _ _=>sq_nonneg _))
  have hh:=mul_le_mul_of_nonneg_right (thermal_linear_error (by linarith : 0≤β) hb hp hwindow) hm
  linarith only [hh]

/-- The correction preserves the actual mean even when the original score has nonzero mean. -/
theorem correction_mean_zero (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) :
    (∫B,quadraticCorrection (fiberCost n j β α V S a) C B ∂law (fiberCost n j β α V S a))=0:=
  quadraticCorrection_mean_zero _ (smooth_fiberCost n j β α V S a) C

end Mettapedia.QuantumTheory.YangMills.WilsonCurvedCorrectionMoments
