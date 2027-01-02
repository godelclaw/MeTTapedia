/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing

/-!
# Depth-uniform forcing for actual selected current Wilson scores

Varying a coarsest independent root coordinate in the actual normalized
history cost changes only its two adjacent kernel layers. The exact
coordinate score stabilizes after two root layers, at every configuration
and retained field. No kernel is removed from the integrated law.

For alpha >= 4 and every flat retained field, the complete kinetic row
form P controls these first two root layers by

`mass(prefix B) <= N * P(B)`,
`N = (2 * Gamma + 8/9) / Gamma^2`, `Gamma = 1/(147474*pi^2)`.

There is no counting-mass gap for the entire history. Genuine third jets
of the actual adjacent factors include their normalized radial terms.
Each root enters at most 67 factors. For 4 <= alpha <= 8, beta >= 1 and
source frames bounded by a >= 0, the coordinate score Hessian at the
origin has squared bound

`(134 * beta * factorThirdBudget * a * N)^2 * P(B) * P(C)`.

These parameters precede volume, finite depth, flat background and frames.

At the identity background, a selected set of coarsest roots with zero
complementary shift has exactly this coordinate score. Under its actual
complementary Haar law, the same coefficients that cancel the full
bilinear quadratic score jet satisfy, for each colour,

`P(complementL (axis_c (C_c B))) <=
 (67 * factorThirdBudget * a * N)^2 * P(complementL B)`.

The correction has zero value and first jet, and the corrected score has
zero mean under the unchanged normalized law. The existing signed Hessian
identity retains the corrected second moment and both derivative contacts;
its selected Haar contact remains 2/3, separate from the auxiliary 4/3 in
the coefficient equation.

These are origin forcing and kinetic coefficient estimates. They do not
bound a spatial norm of the inverse correction, nonzero compensating
history shifts, curved-background equations, full-law remainder moments,
normalized bad-region interfaces or a positive signed reserve. No actual
kinetic-relative source constant, running-coupling gain or repeated
nonlinear integration theorem is inferred from them.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreForcing
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedRootedHistory SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedRooted SU2WilsonAveragedPaths SU2WilsonAveragedRegional
open WilsonFlatKineticElimination WilsonFlatKineticComparison WilsonHaarCompensation
open SU2WilsonAveragedSmallFieldHessian WilsonHistoryNormalizerBudget WilsonConditionalThird SU2WilsonAveragedResolvent SU2WilsonAveragedHaarQuadratic
open WilsonBoundaryScoreForcing
open WilsonConditionalCenter (logFactor)
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.LocalConvexity
open WilsonHaarSchurResponse (CoarseTangent)

/-- Keep older coordinates and set the newly introduced root layer to zero. -/
def insertOld (n j : ℕ) : HistoryTangent n j→L[ℝ] HistoryTangent n (j+1):=
  LinearMap.toContinuousLinearMap
    {toFun:=fun B=>Sum.elim B 0
     map_add':=by intro B C;funext i;cases i <;> simp
     map_smul':=by intro t B;funext i;cases i <;> simp}

/-- The coarsest source direction, embedded in the complete independent history. -/
def currentLift (n : ℕ) : (j : ℕ) → Tangent n→L[ℝ] HistoryTangent n j
  | 0=>ContinuousLinearMap.id ℝ _
  | j+1=>(insertOld n j).comp (currentLift n j)

lemma currentLift_inl (n j : ℕ) (A : Tangent n) (i : NoiseIndex n j) :
    currentLift n (j+1) A (.inl i)=currentLift n j A i :=rfl

lemma currentLift_inr (n j : ℕ) (A : Tangent n) (i : RootIndex (scaleIndex n (j+1))) :
    currentLift n (j+1) A (.inr i)=0 :=rfl

lemma olderL_currentLift (n j : ℕ) (A : Tangent n) :
    olderL n j (currentLift n (j+1) A)=currentLift n j A :=rfl

/-- Project to the newest independent root layer. -/
def topL (n : ℕ) : (j : ℕ) → HistoryTangent n j→L[ℝ] Tangent (scaleIndex n j)
  | 0=>ContinuousLinearMap.id ℝ _
  | _j+1=>ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (.inr i))

lemma topL_currentLift (n j : ℕ) (A : Tangent n) :
    topL n (j+1) (currentLift n (j+1) A)=0 :=rfl

lemma finest_fixedChart_top (n : ℕ) (j : ℕ) (V : Field n) (B : HistoryTangent n j) :
    finestField n j (fixedChart n j V B)=
      rootedChart (scaleIndex n j) (referenceFamily n V j) (topL n j B) :=by
  cases j <;> rfl

/-- The exact adjacent normalized cost increment, including the Wilson-action subtraction. -/
def layerCost (n j : ℕ) (β α : ℝ) (V : Field n) (B : HistoryTangent n (j+1)) : ℝ:=
  jointCost β α (finestField n j (fixedChart n j V (olderL n j B)))
    (finestField n (j+1) (fixedChart n (j+1) V B))-
      β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
        (finestField n j (fixedChart n j V (olderL n j B)))

lemma fixedChartCost_succ (n j : ℕ) (β α : ℝ) (V : Field n) (B : HistoryTangent n (j+1)) :
    fixedChartCost n (j+1) β α V B=fixedChartCost n j β α V (olderL n j B)+layerCost n j β α V B :=by
  have hh:=historyCost_succ n j β α V (fixedChart n (j+1) V B)
  change fixedChartCost n (j+1) β α V B=
    jointCost β α (finestField n j (fixedChart n j V (olderL n j B)))
      (finestField n (j+1) (fixedChart n (j+1) V B))+fixedChartCost n j β α V (olderL n j B)-
        β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
          (finestField n j (fixedChart n j V (olderL n j B))) at hh
  unfold layerCost
  linarith only [hh]

lemma layerCost_current_ray (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : HistoryTangent n (j+2)) (A : Tangent n) (t : ℝ) :
    layerCost n (j+1) β α V (B+t • currentLift n (j+2) A)=layerCost n (j+1) β α V B :=by
  unfold layerCost
  simp only [finest_fixedChart_top,map_add,map_smul,olderL_currentLift,
    topL_currentLift,smul_zero,add_zero]

def coordinateScore (n j : ℕ) (β α : ℝ) (V : Field n) (A : Tangent n) (B : HistoryTangent n j) : ℝ:=
  fderiv ℝ (fixedChartCost n j β α V) B (currentLift n j A)

/-- Further layers are independent of a coarsest coordinate variation; they remain in the law. -/
lemma coordinateScore_succ (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : Tangent n) (B : HistoryTangent n (j+2)) :
    coordinateScore n (j+2) β α V A B=
      coordinateScore n (j+1) β α V A (olderL n (j+1) B) :=by
  have he (t : ℝ) : fixedChartCost n (j+2) β α V (B+t • currentLift n (j+2) A)=
      fixedChartCost n (j+1) β α V (olderL n (j+1) B+t • currentLift n (j+1) A)+
        layerCost n (j+1) β α V B :=by
    rw [fixedChartCost_succ,layerCost_current_ray]
    simp only [map_add,map_smul,olderL_currentLift]
  have h1:=deriv_ray ((contDiff_fixedChartCost n (j+2) β α V).differentiable (by simp))
    B (currentLift n (j+2) A) 0
  have h2:=deriv_ray ((contDiff_fixedChartCost n (j+1) β α V).differentiable (by simp))
    (olderL n (j+1) B) (currentLift n (j+1) A) 0
  simp only [zero_smul,add_zero] at h1 h2
  have hh : (fun t : ℝ=>fixedChartCost n (j+2) β α V (B+t • currentLift n (j+2) A))=
      fun t=>fixedChartCost n (j+1) β α V (olderL n (j+1) B+t • currentLift n (j+1) A)+
        layerCost n (j+1) β α V B :=funext he
  rw [hh,deriv_add_const] at h1
  exact h1.symm.trans h2

lemma norm_topL_le (n j : ℕ) : ‖topL n j‖≤1 :=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr
  intro i
  cases j with
  | zero=>exact norm_le_pi_norm B i
  | succ j=>exact norm_le_pi_norm B (.inr i)

lemma norm_olderL_le (n j : ℕ) : ‖olderL n j‖≤1 :=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr (fun i=>norm_le_pi_norm B (.inl i))

lemma norm_jet_comp_linear_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F→G) (hf : ContDiff ℝ ω f) (L : E→L[ℝ] F) (hL : ‖L‖≤1) (X : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (f ∘ L) X‖≤‖iteratedFDeriv ℝ k f (L X)‖ :=by
  rw [L.iteratedFDeriv_comp_right hf X (by simp)]
  have hh:=ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k f (L X)) (fun _=>L)
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _=>norm_nonneg L) (fun _ _=>hL)) (norm_nonneg _)).trans_eq
  exact mul_one _

lemma norm_jet_comp_zero_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F→G) (hf : ContDiff ℝ ω f) (L : E→L[ℝ] F) (hL : ‖L‖≤1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (f ∘ L) 0‖≤‖iteratedFDeriv ℝ k f 0‖ :=by
  simpa only [map_zero] using norm_jet_comp_linear_le f hf L hL (0:E) k

open SU2WilsonJets

lemma jet_comp_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F→ℍ) {M : ℝ}
    (hf : JetBoundAt f 0 M) (L : E→L[ℝ] F) (hL : ‖L‖≤1) :
    JetBoundAt (f ∘ L) 0 M :=
  ⟨hf.1.comp L.contDiff,fun k=>(norm_jet_comp_zero_le f hf.1 L hL k).trans (hf.2 k)⟩

lemma inner_jet_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v q : E→ℍ) (X : E) {L M : ℝ} (hL : 0≤L) (hM : 0≤M)
    (hv : JetBoundAt v X L) (hq : JetBoundAt q X M) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun Y=>⟪v Y,q Y⟫_ℝ) X‖≤(L+M)^k :=by
  have hj:=jet_mul hL hM hv (jet_star hq)
  have he : (fun Y=>⟪v Y,q Y⟫_ℝ)=realCLM∘(fun Y=>v Y*star (q Y)):=by
    funext Y;rw [Quaternion.inner_def];rfl
  rw [he]
  have hh:=realCLM.norm_iteratedFDeriv_comp_left (x:=X) hj.1.contDiffAt (by simp : (k:ℕ∞ω)≤ω)
  exact hh.trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans
    ((one_mul _).le.trans (hj.2 k)))

lemma inner_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v q : E→ℍ) {L M : ℝ} (hL : 0≤L) (hM : 0≤M)
    (hv : JetBoundAt v 0 L) (hq : JetBoundAt q 0 M) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun X=>⟪v X,q X⟫_ℝ) 0‖≤(L+M)^k :=
  inner_jet_at v q 0 hL hM hv hq k

lemma relativeKernelCost_change_retained (s : ℝ) (q : ℍ) (v w : SU2) :
    relativeKernelCost s q v=relativeKernelCost s q w-
      s*(⟪quaternion v,q⟫_ℝ-⟪quaternion w,q⟫_ℝ) :=by
  have hh:=log_rho_difference s q v w
  unfold relativeKernelCost
  change -Real.log (rho s q v)+Real.log (rho s 1 1)=
    (-Real.log (rho s q w)+Real.log (rho s 1 1))-s*(pairing v q-pairing w q)
  linarith only [hh]

/-- The new kernel has variable retained links; its normalized radial third jet is retained. -/
lemma new_kernel_third_bound (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (l : Link 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 3 (fun B : HistoryTangent n 1=>
      kernelFactor n (α*β) 1 V (.inr l) (fun i=>expChart (B i))) 0‖≤2*β*factorThirdBudget :=by
  let R:=referenceLift V
  let M : HistoryTangent n 1→ℍ:=
    (fun X : Tangent (doubleIndex n)=>mean (rootedChart (doubleIndex n) R X) l)∘topL n 1
  let v : HistoryTangent n 1→ℍ:=
    (fun X : Tangent n=>quaternion (rootedChart n V X l))∘olderL n 0
  let w : HistoryTangent n 1→ℍ:=fun _=>quaternion (R l)
  have hM : JetBoundAt M 0 6:=jet_comp_zero _
    ⟨contDiff_mean_rootedChart _ R l,fun k=>rooted_mean_jet_bound _ R 0 (by simp) l k⟩
    (topL n 1) (norm_topL_le n 1)
  have hv : JetBoundAt v 0 3:=jet_comp_zero _
    ⟨contDiff_quaternion_rootedChart n V l,fun k=>rooted_link_jet_bound n V 0 (by simp) l k⟩
    (olderL n 0) (norm_olderL_le n 0)
  have hw : JetBoundAt w 0 0:=jet_const 0 (R l)
  have hb:=factor_third_bound (doubleIndex n) hα0 hα8 hβ R 0 (by simp)
    (fun e=>by
      rw [rootedChart_zero]
      have hf:=SU2WilsonAveragedEntropy.zero_action_mean _
        (WilsonFlatKineticElimination.referenceFamily_flat n V hV 2) e
      change (1/2:ℝ)≤‖mean (referenceLift R) e‖
      change mean (referenceLift R) e = _ at hf
      rw [hf,norm_quaternion];norm_num) (.inr l)
  have hbase:=norm_jet_comp_zero_le (logFactor (doubleIndex n) β α R (.inr l))
    (analytic_logFactor _ _ _ _ _) (topL n 1) (norm_topL_le n 1) 3
  have hpair:=inner_jet_bound v M (by norm_num) (by norm_num) hv hM 3
  have hconst:=inner_jet_bound w M (by norm_num) (by norm_num) hw hM 3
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
    (hfn.of_le (by simp)).contDiffAt (((contDiff_const : ContDiff ℝ ω (fun _ : HistoryTangent n 1=>(α*β))).smul hd).of_le (by simp)).contDiffAt]
  rw [iteratedFDeriv_const_smul_apply (hd.of_le (by simp)).contDiffAt]
  have hD : ‖iteratedFDeriv ℝ 3 d 0‖≤945 :=by
    change ‖iteratedFDeriv ℝ 3
      ((fun B=>⟪v B,M B⟫_ℝ)-(fun B=>⟪w B,M B⟫_ℝ)) 0‖≤945
    rw [iteratedFDeriv_sub_apply (i:=3) ((hv.1.inner ℝ hM.1).of_le (by simp)).contDiffAt
      ((hw.1.inner ℝ hM.1).of_le (by simp)).contDiffAt]
    have ht:=norm_sub_le (iteratedFDeriv ℝ 3 (fun B=>⟪v B,M B⟫_ℝ) 0)
      (iteratedFDeriv ℝ 3 (fun B=>⟪w B,M B⟫_ℝ) 0)
    norm_num at hpair hconst
    linarith only [ht,hpair,hconst]
  have hn:=norm_sub_le (iteratedFDeriv ℝ 3 f 0) ((α*β) • iteratedFDeriv ℝ 3 d 0)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα0 (by linarith : 0≤β))] at hn
  have hβ0 : 0≤β:=by linarith
  have hs:=mul_le_mul_of_nonneg_right hα8 hβ0
  have hp:=mul_le_mul_of_nonneg_left hD (mul_nonneg hα0 hβ0)
  have hBudget : 7560≤factorThirdBudget :=by
    have hr:=radialJetBudget_pos
    dsimp [factorThirdBudget,kernelJetBudget,normJetBudget]
    nlinarith only [hr]
  change ‖iteratedFDeriv ℝ 3 f 0‖≤_ at hbase
  nlinarith only [hn,hbase,hb,hp,hs,hβ0,mul_nonneg hβ0 (sub_nonneg.mpr hBudget)]


/-- The adjacent root gap with the unfixed retained tangent charged explicitly. -/
lemma root_gap_in_history {α : ℝ} (hα : 4≤α) (n j : ℕ)
    (F : ∀k, Field (scaleIndex n k))
    (hf : ∀k, SU2WilsonAssembly.ScaleTwo.totalAction _ (F k)=0)
    (hb : ∀k, blockField (F (k+1))=F k)
    (hfirst : F 1=referenceLift (F 0))
    (H : JetHistory n (j+1)) (hpH : PureHistory n (j+1) H) (D : Tangent n)
    (hq : jetCoarse (doubleIndex n) j (rebaseJets n j H)=rootJet n D) :
    currentRate*mass D≤jetCost F α (j+1) H+(8/9:ℝ)*countingMass (jetCoarse n (j+1) H) :=by
  let R:=rebaseJets n j H
  have hp:=rebaseJets_pure n j H hpH
  have hc:=uniform_covariant_history_coercivity (by linarith : 0<α) (doubleIndex n)
    (shiftFamily F) (shiftFamily_flat F hf) (shiftFamily_block F hb) j R hp
  have he : 0≤fieldEnergy (referenceLift (F 0)) (rootJet n D):=fieldEnergy_nonneg _ _
  have hr:=mul_le_mul_of_nonneg_right (softRate_four_le hα) he
  change MaxwellAveragedSoft.softRate α*fieldEnergy (F 1) (jetCoarse (doubleIndex n) j R)≤
    jetCost (shiftFamily F) α j R at hc
  change jetCoarse (doubleIndex n) j R=rootJet n D at hq
  rw [hq,hfirst] at hc
  have hk:=root_classical_gap n (F 0) (hf 0) D
  have hm : firstMismatch F j H=jetCoarse n (j+1) H-rootBlockL n (F 0) D :=by
    unfold firstMismatch
    rw [hq,hfirst,blockDerivative_rootJet n (F 0) (hf 0)]
  have htri : countingMass (rootBlockL n (F 0) D)≤
      2*countingMass (jetCoarse n (j+1) H-rootBlockL n (F 0) D)+
      2*countingMass (jetCoarse n (j+1) H) :=by
    unfold countingMass
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_le_sum
    intro l _
    have ht:=norm_sub_le (jetCoarse n (j+1) H l)
      (jetCoarse n (j+1) H l-rootBlockL n (F 0) D l)
    rw [sub_sub_cancel] at ht
    have hs:=sq_nonneg (‖jetCoarse n (j+1) H l‖-‖jetCoarse n (j+1) H l-rootBlockL n (F 0) D l‖)
    have hp:0≤‖jetCoarse n (j+1) H l‖+‖jetCoarse n (j+1) H l-rootBlockL n (F 0) D l‖:=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hh:‖rootBlockL n (F 0) D l‖^2≤
        (‖jetCoarse n (j+1) H l‖+‖jetCoarse n (j+1) H l-rootBlockL n (F 0) D l‖)^2:=
      (sq_le_sq₀ (norm_nonneg _) hp).mpr ht
    change ‖rootBlockL n (F 0) D l‖^2≤
      2*‖jetCoarse n (j+1) H l-rootBlockL n (F 0) D l‖^2+2*‖jetCoarse n (j+1) H l‖^2
    nlinarith only [hs,hh]
  have heq:=rebaseJets_cost F α j H
  rw [hm] at heq
  have hn:=countingMass_nonneg (jetCoarse n (j+1) H-rootBlockL n (F 0) D)
  have hbα:=mul_le_mul_of_nonneg_right hα hn
  rw [currentRate,←kineticRate_four_eq]
  change WilsonConditionalKinetic.kineticRate 4/9*SU2HaarLaplace.coordinateMass D≤_
  nlinarith only [hc,hr,hk,heq,hbα,hn,htri]

/-- Retain the first two independent root layers and discard all finer coordinates. -/
def prefixL (n : ℕ) : (j : ℕ) → HistoryTangent n (j+1)→L[ℝ] HistoryTangent n 1
  | 0=>ContinuousLinearMap.id ℝ _
  | j+1=>(prefixL n j).comp (olderL n (j+1))

lemma coordinateScore_prefix (n : ℕ) : ∀j (β α : ℝ) (V : Field n) (A : Tangent n)
    (B : HistoryTangent n (j+1)),
    coordinateScore n (j+1) β α V A B=coordinateScore n 1 β α V A (prefixL n j B) :=by
  intro j
  induction j with
  | zero=>intro β α V A B;rfl
  | succ j ih=>intro β α V A B;rw [coordinateScore_succ];exact ih β α V A _

lemma second_rebaseJets (n : ℕ) : ∀j (A : CoarseTangent n) (B : HistoryTangent n (j+1)),
    jetCoarse (doubleIndex (doubleIndex n)) j
      (rebaseJets (doubleIndex n) j (rebaseJets n (j+1) (historyJets n (j+1) (A,B))))=
      rootJet (doubleIndex n) (topL n 1 (prefixL n j B)) :=by
  intro j
  induction j with
  | zero=>intro A B;rfl
  | succ j ih=>intro A B;exact ih A (fun i=>B (.inl i))

lemma coarsest_prefix (n : ℕ) : ∀j (B : HistoryTangent n (j+1)),
    coarsestL n 1 (prefixL n j B)=coarsestL n (j+1) B :=by
  intro j
  induction j with
  | zero=>intro B;rfl
  | succ j ih=>intro B;exact ih (fun i=>B (.inl i))

/-- A second application of the adjacent gap keeps its retained-layer debit explicit. -/
lemma second_kinetic_gap {α : ℝ} (hα : 4≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (B : HistoryTangent n (j+1)) :
    currentRate*mass (topL n 1 (prefixL n j B))≤
      ‖noiseRows n (j+1) α V B‖^2+(8/9:ℝ)*mass (coarsestL n (j+1) B) :=by
  let F:=referenceFamily n V
  let H:=historyJets n (j+1) (0,B)
  let R:=rebaseJets n (j+1) H
  have hp:=rebaseJets_pure n (j+1) H (historyJets_pure n (j+1) (0,B))
  have hh:=root_gap_in_history hα (doubleIndex n) j (shiftFamily F)
    (shiftFamily_flat F (WilsonFlatKineticElimination.referenceFamily_flat n V hV))
    (shiftFamily_block F (fun k=>WilsonBlockGauge.blockField_referenceLift _))
    (by rfl) R hp (topL n 1 (prefixL n j B)) (second_rebaseJets n j 0 B)
  have hq:=coarsest_rebaseJets n (j+1) 0 B
  change jetCoarse (doubleIndex n) (j+1) R=rootJet n (coarsestL n (j+1) B) at hq
  rw [hq,rootJet_mass] at hh
  have he:=rebaseJets_cost F α (j+1) H
  have hn:=countingMass_nonneg (firstMismatch F (j+1) H)
  have hmul:=mul_nonneg (by linarith : 0≤α) hn
  have hr:=rowL_norm_sq (by linarith : 0≤α) n (j+1) V hV (0,B)
  change ‖rowL n (j+1) α V (0,B)‖^2=jetCost F α (j+2) H at hr
  rw [rowL_split,map_zero,add_zero] at hr
  change currentRate*mass (topL n 1 (prefixL n j B))≤
    jetCost (shiftFamily F) α (j+1) (rebaseJets n (j+1) H)+
      (8/9:ℝ)*mass (coarsestL n (j+1) B) at hh
  rw [hr,he]
  linarith only [hh,hmul]

lemma prefix_mass (n j : ℕ) (B : HistoryTangent n (j+1)) :
    mass (prefixL n j B)=mass (coarsestL n (j+1) B)+mass (topL n 1 (prefixL n j B)) :=by
  rw [←coarsest_prefix n j B]
  change (∑i : RootIndex n⊕RootIndex (doubleIndex n), ‖prefixL n j B i‖^2)=
    (∑i : RootIndex n, ‖prefixL n j B (.inl i)‖^2)+
      ∑i : RootIndex (doubleIndex n), ‖prefixL n j B (.inr i)‖^2
  exact Fintype.sum_sum_type _

/-- Depth-independent counting-mass price for the first two root layers only. -/
def twoLayerBudget : ℝ :=(2*currentRate+8/9)/currentRate^2

lemma twoLayerBudget_pos : 0<twoLayerBudget :=by
  unfold twoLayerBudget
  positivity [currentRate_pos]

/-- The complete kinetic row form controls the two layers on which the coarsest score depends. -/
lemma prefix_kinetic_gap {α : ℝ} (hα : 4≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (B : HistoryTangent n (j+1)) :
    mass (prefixL n j B)≤twoLayerBudget*‖noiseRows n (j+1) α V B‖^2 :=by
  have h1:=coarsest_kinetic_gap hα n (j+1) V hV B
  change currentRate*mass (coarsestL n (j+1) B)≤_ at h1
  have h2:=second_kinetic_gap hα n j V hV B
  have h2r:=mul_le_mul_of_nonneg_left h2 currentRate_pos.le
  have h1c:=mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤8/9)
  have h1r:=mul_le_mul_of_nonneg_left h1 currentRate_pos.le
  have he : twoLayerBudget*‖noiseRows n (j+1) α V B‖^2=
      ((2*currentRate+8/9)*‖noiseRows n (j+1) α V B‖^2)/currentRate^2 :=by
    unfold twoLayerBudget;ring
  rw [he]
  apply (le_div_iff₀ (sq_pos_of_pos currentRate_pos)).mpr
  rw [prefix_mass]
  nlinarith only [h2r,h1c,h1r]


open WilsonConditionalCenter (logFactor)
open SU2WilsonAveragedSmallFieldVariance

def chartFactor (n j : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n j)
    (B : HistoryTangent n j) : ℝ:=factorValue n j β α V f (fun i=>expChart (B i))

lemma analytic_chartFactor_one (n : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n 1) :
    ContDiff ℝ ω (chartFactor n 1 β α V f) :=by
  cases f with
  | inl p=>
    change ContDiff ℝ ω ((logFactor (doubleIndex n) β α (referenceLift V) (.inl p))∘topL n 1)
    exact (analytic_logFactor _ _ _ _ _).comp (topL n 1).contDiff
  | inr k=>cases k with
    | inl l=>
      change ContDiff ℝ ω ((logFactor n β α V (.inr l))∘olderL n 0)
      exact (analytic_logFactor _ _ _ _ _).comp (olderL n 0).contDiff
    | inr l=>
      change ContDiff ℝ ω (fun B : HistoryTangent n 1=>relativeKernelCost (α*β)
        (mean (rootedChart (doubleIndex n) (referenceLift V) (topL n 1 B)) l)
        (rootedChart n V (olderL n 0 B) l))
      exact contDiff_relativeKernelCost_all (α*β) _ _
        ((contDiff_mean_rootedChart _ _ _).comp (topL n 1).contDiff)
        ((contDiff_quaternion_rootedChart _ _ _).comp (olderL n 0).contDiff)

lemma chartFactor_one_third_bound (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (f : FactorIndex n 1) :
    ‖iteratedFDeriv ℝ 3 (chartFactor n 1 β α V f) 0‖≤2*β*factorThirdBudget :=by
  cases f with
  | inl p=>
    have hc:=norm_jet_comp_zero_le (logFactor (doubleIndex n) β α (referenceLift V) (.inl p))
      (analytic_logFactor _ _ _ _ _) (topL n 1) (norm_topL_le n 1) 3
    have hb:=factor_third_bound (doubleIndex n) hα0 hα8 hβ (referenceLift V) 0 (by simp)
      (fun e=>by
        rw [rootedChart_zero]
        have hf:=SU2WilsonAveragedEntropy.zero_action_mean _
          (WilsonFlatKineticElimination.referenceFamily_flat n V hV 2) e
        change (1/2:ℝ)≤‖mean (referenceFamily n V 2) e‖
        rw [hf,norm_quaternion];norm_num) (.inl p)
    have hh:=hc.trans hb
    change ‖iteratedFDeriv ℝ 3 (chartFactor n 1 β α V (.inl p)) 0‖≤β*factorThirdBudget at hh
    exact hh.trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorThirdBudget_pos.le])
  | inr k=>cases k with
    | inl l=>
      have hc:=norm_jet_comp_zero_le (logFactor n β α V (.inr l))
        (analytic_logFactor _ _ _ _ _) (olderL n 0) (norm_olderL_le n 0) 3
      have hb:=factor_third_bound n hα0 hα8 hβ V 0 (by simp)
        (fun e=>by
          rw [rootedChart_zero]
          have hf:=SU2WilsonAveragedEntropy.zero_action_mean _
            (WilsonFlatKineticElimination.referenceFamily_flat n V hV 1) e
          change (1/2:ℝ)≤‖mean (referenceFamily n V 1) e‖
          rw [hf,norm_quaternion];norm_num) (.inr l)
      have hh:=hc.trans hb
      change ‖iteratedFDeriv ℝ 3 (chartFactor n 1 β α V (.inr (.inl l))) 0‖≤β*factorThirdBudget at hh
      exact hh.trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorThirdBudget_pos.le])
    | inr l=>exact new_kernel_third_bound n hα0 hα8 hβ V hV l

section FiniteMask
variable {I : Type*} [Fintype I]

def mask (S : Finset I) : (I→Vector)→L[ℝ] (I→Vector):=
  (insertCoordinates S).comp (ContinuousLinearMap.pi (fun i : S=>ContinuousLinearMap.proj i.val))

omit [Fintype I] in
lemma mask_apply (S : Finset I) (A : I→Vector) (i : I) :
    mask S A i=if i∈S then A i else 0 :=by
  simp only [mask,ContinuousLinearMap.comp_apply,insertCoordinates_apply,
    ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply]
  split_ifs <;> rfl

lemma norm_mask_le (S : Finset I) {a : ℝ} (ha : 0≤a) (A : I→Vector) (hA : ∀i,‖A i‖≤a) :
    ‖mask S A‖≤a :=by
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  rw [mask_apply]
  split_ifs
  · exact hA i
  · simpa using ha

lemma mask_square (S : Finset I) (A : I→Vector) :
    ‖mask S A‖^2≤∑i∈S,‖A i‖^2 :=by
  have hsum : 0≤∑i∈S,‖A i‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hn : ‖mask S A‖≤Real.sqrt (∑i∈S,‖A i‖^2):=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hsum,mask_apply]
    split_ifs with hi
    · exact Finset.single_le_sum (fun k (_ : k∈S)=>sq_nonneg ‖A k‖) hi
    · simpa using hsum
  have hh:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  rwa [Real.sq_sqrt hsum] at hh

end FiniteMask

lemma chartFactor_project (n j : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n j) :
    chartFactor n j β α V f=(chartFactor n j β α V f)∘mask (factorSupport n j f) :=by
  funext B
  apply factorValue_depends n j β α V f
  intro i hi
  rw [mask_apply,ite_eq_left hi]

lemma factor_support_sum_all (n j : ℕ) (a : NoiseIndex n j→ℝ) (ha : ∀i,0≤a i) :
    (∑f : FactorIndex n j,∑i∈factorSupport n j f,a i)≤67*∑i,a i :=by
  have he : (∑f : FactorIndex n j,∑i∈factorSupport n j f,a i)=
      ∑i : NoiseIndex n j,∑f∈(univ : Finset (FactorIndex n j)).filter (fun f=>i∈factorSupport n j f),a i :=by
    simp only [sum_filter]
    calc
      _=∑f : FactorIndex n j,∑i : NoiseIndex n j,if i∈factorSupport n j f then a i else 0:=by simp
      _=_:=sum_comm
  rw [he,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (ha i)
  exact_mod_cast factor_incidence_le n j i

lemma sum_mask_square (n j : ℕ) (B : HistoryTangent n j) :
    (∑f : FactorIndex n j,‖mask (factorSupport n j f) B‖^2)≤67*mass B :=by
  calc
    _≤∑f : FactorIndex n j,∑i∈factorSupport n j f,‖B i‖^2:=sum_le_sum (fun f _=>mask_square _ B)
    _≤_:=factor_support_sum_all n j _ (fun _=>sq_nonneg _)

lemma score_second_eq_third {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (hf : ContDiff ℝ ω f) (X A B C : E) :
    fderiv ℝ (fderiv ℝ (fun Y=>fderiv ℝ f Y A)) X B C=
      iteratedFDeriv ℝ 3 f X ![B,C,A] :=by
  have he:=iteratedFDeriv_two_apply (𝕜:=ℝ) (fun Y=>fderiv ℝ f Y A) X ![B,C]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at he
  rw [←he]
  rw [iteratedFDeriv_clm_apply_const_apply (hf.fderiv_right (by simp)) (by simp : (2:ℕ∞ω)≤ω)]
  have hh:=iteratedFDeriv_succ_apply_right (𝕜:=ℝ) (f:=f) (x:=X) ![B,C,A]
  have hi : Fin.init ![B,C,A]=![B,C]:=by
    ext i;fin_cases i <;> rfl
  rw [hi] at hh
  simpa using hh.symm

lemma chartFactor_third_local (n j : ℕ) {α β a : ℝ}
    (hβ : 1≤β) (ha : 0≤a) (V : Field n)
    (hfactors : ∀f,ContDiff ℝ ω (chartFactor n j β α V f))
    (hthird : ∀f,‖iteratedFDeriv ℝ 3 (chartFactor n j β α V f) 0‖≤2*β*factorThirdBudget)
    (f : FactorIndex n j) (D B C : HistoryTangent n j) (hD : ∀i,‖D i‖≤a) :
    |iteratedFDeriv ℝ 3 (chartFactor n j β α V f) 0 ![B,C,D]|≤
      (2*β*factorThirdBudget*a)*‖mask (factorSupport n j f) B‖*‖mask (factorSupport n j f) C‖ :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α V f
  have hf:=hfactors f
  have hd:=P.iteratedFDeriv_comp_right hf 0 (by simp : (3:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 3 (F ∘ P) 0=_ at hd
  rw [←chartFactor_project n j β α V f,map_zero] at hd
  change |iteratedFDeriv ℝ 3 F 0 ![B,C,D]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 3 F 0).le_opNorm (fun i : Fin 3=>P (![B,C,D] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at hh
  have hb:=hthird f
  have hp:=norm_mask_le (factorSupport n j f) ha D hD
  change ‖P D‖≤a at hp
  change ‖iteratedFDeriv ℝ 3 F 0‖≤_ at hb
  have hpay:=mul_le_mul hb hp (norm_nonneg (P D))
    (mul_nonneg (by linarith : (0:ℝ)≤2*β) factorThirdBudget_pos.le)
  have hmul:=mul_le_mul_of_nonneg_right hpay (mul_nonneg (norm_nonneg (P B)) (norm_nonneg (P C)))
  change _≤(2*β*factorThirdBudget*a)*‖P B‖*‖P C‖
  exact hh.trans (by nlinarith only [hmul])

/-- Support incidence converts proved local factor jets into a volume-independent mass estimate. -/
lemma cost_third_mass_sq (n j : ℕ) {α β a : ℝ}
    (hβ : 1≤β) (ha : 0≤a) (V : Field n)
    (hfactors : ∀f,ContDiff ℝ ω (chartFactor n j β α V f))
    (hthird : ∀f,‖iteratedFDeriv ℝ 3 (chartFactor n j β α V f) 0‖≤2*β*factorThirdBudget)
    (D B C : HistoryTangent n j) (hD : ∀i,‖D i‖≤a) :
    (iteratedFDeriv ℝ 3 (fixedChartCost n j β α V) 0 ![B,C,D])^2≤
      (134*β*factorThirdBudget*a)^2*mass B*mass C :=by
  have he : fixedChartCost n j β α V=fun X=>∑f : FactorIndex n j,chartFactor n j β α V f X :=by
    funext X
    exact fixedCost_eq_sum_factorValue n j β α V (fun i=>expChart (X i))
  have hsum : iteratedFDeriv ℝ 3 (fixedChartCost n j β α V) 0 ![B,C,D]=
      ∑f : FactorIndex n j, iteratedFDeriv ℝ 3 (chartFactor n j β α V f) 0 ![B,C,D] :=by
    rw [he,iteratedFDeriv_fun_sum_apply (fun f _=>(hfactors f).contDiffAt.of_le (by simp))]
    exact _root_.sum_apply _ _ _
  let x : FactorIndex n j→ℝ:=fun f=>‖mask (factorSupport n j f) B‖
  let y : FactorIndex n j→ℝ:=fun f=>‖mask (factorSupport n j f) C‖
  have hbd : |iteratedFDeriv ℝ 3 (fixedChartCost n j β α V) 0 ![B,C,D]|≤
      (2*β*factorThirdBudget*a)*(∑f,x f*y f) :=by
    rw [hsum,Finset.mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro f _
    simpa only [mul_assoc] using chartFactor_third_local n j hβ ha V hfactors hthird f D B C hD
  have hxy : (∑f,x f*y f)^2≤(∑f,(x f)^2)*(∑f,(y f)^2):=sum_mul_sq_le_sq_mul_sq _ _ _
  have hx:=sum_mask_square n j B
  have hy:=sum_mask_square n j C
  have hmB : 0≤mass B:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hmC : 0≤mass C:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hpay:=mul_le_mul hx hy (sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity : 0≤67*mass B)
  have hprod : 0≤(∑f,x f*y f):=sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs : (iteratedFDeriv ℝ 3 (fixedChartCost n j β α V) 0 ![B,C,D])^2≤
      ((2*β*factorThirdBudget*a)*(∑f,x f*y f))^2 :=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
      (by positivity [factorThirdBudget_pos] : 0≤(2*β*factorThirdBudget*a)*(∑f,x f*y f))).mpr hbd
  have hh:=mul_le_mul_of_nonneg_left (hxy.trans hpay) (sq_nonneg (2*β*factorThirdBudget*a))
  dsimp [x,y] at hh
  nlinarith only [hs,hh]

lemma cost_one_third_mass_sq (n : ℕ) {α β a : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (D B C : HistoryTangent n 1) (hD : ∀i,‖D i‖≤a) :
    (iteratedFDeriv ℝ 3 (fixedChartCost n 1 β α V) 0 ![B,C,D])^2≤
      (134*β*factorThirdBudget*a)^2*mass B*mass C :=
  cost_third_mass_sq n 1 hβ ha V (analytic_chartFactor_one n β α V)
    (chartFactor_one_third_bound n hα0 hα8 hβ V hV) D B C hD

lemma cost_zero_third_mass_sq (n : ℕ) {α β a : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (D B C : HistoryTangent n 0) (hD : ∀i,‖D i‖≤a) :
    (iteratedFDeriv ℝ 3 (fixedChartCost n 0 β α V) 0 ![B,C,D])^2≤
      (134*β*factorThirdBudget*a)^2*mass B*mass C :=by
  apply cost_third_mass_sq n 0 hβ ha V
    (fun f=>analytic_logFactor n β α V f) _ D B C hD
  intro f
  have hb:=factor_third_bound n hα0 hα8 hβ V 0 (by simp)
    (fun e=>by
      rw [rootedChart_zero]
      have hf:=SU2WilsonAveragedEntropy.zero_action_mean _
        (WilsonFlatKineticElimination.referenceFamily_flat n V hV 1) e
      change (1/2:ℝ)≤‖mean (referenceFamily n V 1) e‖
      rw [hf,norm_quaternion];norm_num) f
  exact hb.trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorThirdBudget_pos.le])


lemma currentLift_bound (n : ℕ) : ∀j (A : Tangent n) {a : ℝ} (_ha : 0≤a)
    (_hA : ∀i,‖A i‖≤a) (i : NoiseIndex n j),‖currentLift n j A i‖≤a :=by
  intro j
  induction j with
  | zero=>intro A a _ha hA i;exact hA i
  | succ j ih=>intro A a ha hA i;cases i with
    | inl i=>exact ih A ha hA i
    | inr i=>simpa only [currentLift_inr,norm_zero] using ha

lemma contDiff_coordinateScore (n j : ℕ) (β α : ℝ) (V : Field n) (A : Tangent n) :
    ContDiff ℝ ω (coordinateScore n j β α V A) :=by
  exact ((contDiff_fixedChartCost n j β α V).fderiv_right (by simp)).clm_apply contDiff_const

lemma coordinateScore_second_kinetic_sq_succ {α β a : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : Tangent n) (hA : ∀i,‖A i‖≤a) (B C : HistoryTangent n (j+1)) :
    (fderiv ℝ (fderiv ℝ (coordinateScore n (j+1) β α V A)) 0 B C)^2≤
      (134*β*factorThirdBudget*a*twoLayerBudget)^2*
        ‖noiseRows n (j+1) α V B‖^2*‖noiseRows n (j+1) α V C‖^2 :=by
  have he : coordinateScore n (j+1) β α V A=(coordinateScore n 1 β α V A)∘prefixL n j:=
    funext (coordinateScore_prefix n j β α V A)
  rw [he]
  have hc:=hessian_comp_linear_apply _ ((contDiff_coordinateScore n 1 β α V A).of_le (by simp))
    (prefixL n j) 0 B C
  change fderiv ℝ (fderiv ℝ ((coordinateScore n 1 β α V A) ∘ prefixL n j)) 0 B C=_ at hc
  rw [hc,map_zero]
  have hs:=score_second_eq_third (fixedChartCost n 1 β α V) (contDiff_fixedChartCost n 1 β α V)
    0 (currentLift n 1 A) (prefixL n j B) (prefixL n j C)
  change fderiv ℝ (fderiv ℝ (coordinateScore n 1 β α V A)) 0 (prefixL n j B) (prefixL n j C)=_ at hs
  rw [hs]
  have hb:=cost_one_third_mass_sq n (by linarith : 0≤α) hα8 hβ ha V hV
    (currentLift n 1 A) (prefixL n j B) (prefixL n j C) (currentLift_bound n 1 A ha hA)
  have hB:=prefix_kinetic_gap hα n j V hV B
  have hC:=prefix_kinetic_gap hα n j V hV C
  have hmC : 0≤mass (prefixL n j C):=sum_nonneg (fun _ _=>sq_nonneg _)
  have hp:=mul_le_mul hB hC hmC (mul_nonneg twoLayerBudget_pos.le (sq_nonneg _))
  have hh:=mul_le_mul_of_nonneg_left hp (sq_nonneg (134*β*factorThirdBudget*a))
  exact hb.trans (by nlinarith only [hh])

lemma currentLift_reconstruct (n : ℕ) : ∀j (D : HistoryTangent n j)
    (_hD : ∀i, (∀k,coarsestIndex n j k≠i)→D i=0),
    currentLift n j (coarsestL n j D)=D :=by
  intro j
  induction j with
  | zero=>intro D _hD;rfl
  | succ j ih=>
    intro D hD
    funext i
    cases i with
    | inl i=>
      have hh:=ih (fun k=>D (.inl k)) (fun k hk=>hD (.inl k) (fun q hq=>hk q (Sum.inl_injective hq)))
      exact congrFun hh i
    | inr i=>
      change 0=D (.inr i)
      exact (hD (.inr i) (by intro k h;cases h)).symm

open WilsonCurrentScoreNormalForm WilsonCurrentWard

/-- Every selected coordinate is a coarsest root of the complete independent history. -/
def IsCurrent {n j : ℕ} (S : Finset (NoiseIndex n j)) : Prop:=
  ∀i∈S, ∃k,coarsestIndex n j k=i

/-- Every finite coarsest root set gives an admissible actual selected set. -/
lemma isCurrent_image (n j : ℕ) (S : Finset (RootIndex n)) :
    IsCurrent (S.image (coarsestIndex n j)) :=by
  intro i hi
  obtain ⟨k,_hk,hki⟩:=Finset.mem_image.mp hi
  exact ⟨k,hki⟩

lemma current_frame_reconstruct (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector) :
    currentLift n j (coarsestL n j (joinSelectedLinear S (A,0)))=joinSelectedLinear S (A,0) :=by
  apply currentLift_reconstruct
  intro i hi
  change (if h : i∈S then A ⟨i,h⟩ else (0 : Vector))=0
  split_ifs with h
  · obtain ⟨k,hk⟩:=hS i h
    exact False.elim (hi k hk)
  · rfl

lemma selected_zero_cost_ray (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (B : Complement n j S→Vector) (t : ℝ) :
    compensatedCost n j β α S A 0 (t,B)=
      fixedChartCost n j β α 1 (complementL S B+t • joinSelectedLinear S (A,0)) :=by
  unfold compensatedCost fixedChartCost fixedChart
  rw [freeHistory_one_eq_fixedRootMap]
  apply congrArg (fun u=>historyCost n j β α (1,fixedRootMap n j 1 u))
  funext i
  change (if h : i∈S then expChart (t • A ⟨i,h⟩) else expChart (t • (0 : Vector))*expChart (B ⟨i,h⟩))=
    expChart ((if h : i∈S then 0 else B ⟨i,h⟩)+t • (if h : i∈S then A ⟨i,h⟩ else (0 : Vector)))
  split_ifs <;> simp only [zero_add,smul_zero,expChart_zero,one_mul,add_zero]

/-- Exact physical selected-source identification at zero complementary shift. -/
lemma selected_score_eq_raw (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (B : Complement n j S→Vector) :
    compensatedScore n j β α S A 0 B=
      fderiv ℝ (fixedChartCost n j β α 1) (complementL S B) (joinSelectedLinear S (A,0)) :=by
  have h1:=deriv_ray ((contDiff_compensatedCost_all n j β α S A 0).differentiable (by simp))
    ((0:ℝ),B) ((1:ℝ),(0 : Complement n j S→Vector)) 0
  have h2:=deriv_ray ((contDiff_fixedChartCost n j β α 1).differentiable (by simp))
    (complementL S B) (joinSelectedLinear S (A,0)) 0
  have he : (fun t : ℝ=>compensatedCost n j β α S A 0 (t,B))=
      fun t=>fixedChartCost n j β α 1 (complementL S B+t • joinSelectedLinear S (A,0)):=
    funext (selected_zero_cost_ray n j β α S A B)
  have hh1 : deriv (fun t : ℝ=>compensatedCost n j β α S A 0 (t,B)) 0=
      compensatedScore n j β α S A 0 B:=by simpa [compensatedScore] using h1
  simp only [zero_smul,add_zero] at h2
  rw [he,h2] at hh1
  exact hh1.symm


/-- Disjoint selected and complementary supports identify the physical score without a BCH approximation. -/
lemma selected_score_eq_coordinate (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hS : IsCurrent S) (A : S→Vector) (B : Complement n j S→Vector) :
    compensatedScore n j β α S A 0 B=
      coordinateScore n j β α 1 (coarsestL n j (joinSelectedLinear S (A,0))) (complementL S B) :=by
  rw [selected_score_eq_raw]
  unfold coordinateScore
  rw [current_frame_reconstruct n j S hS A]


open WilsonCurrentScoreNormalForm WilsonCurrentWard

lemma one_le_twoLayerBudget_mul_rate : 1≤twoLayerBudget*currentRate :=by
  have he : twoLayerBudget*currentRate=2+8/(9*currentRate):=by
    unfold twoLayerBudget
    field_simp [(ne_of_gt currentRate_pos)]
  rw [he]
  have h : (0:ℝ)≤8/(9*currentRate):=by positivity [currentRate_pos]
  linarith only [h]

lemma coarsest_mass_kinetic {α : ℝ} (hα : 4≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (B : HistoryTangent n j) :
    mass (coarsestL n j B)≤twoLayerBudget*‖noiseRows n j α V B‖^2 :=by
  have h1:=coarsest_kinetic_gap hα n j V hV B
  change currentRate*mass (coarsestL n j B)≤_ at h1
  have hmul:=mul_le_mul_of_nonneg_left h1 twoLayerBudget_pos.le
  have hm : 0≤mass (coarsestL n j B):=sum_nonneg (fun _ _=>sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_right one_le_twoLayerBudget_mul_rate hm
  nlinarith only [hmul,hh]

/-- Genuine origin forcing, uniform over volume, finite depth and every flat retained field. -/
lemma coordinateScore_second_kinetic_sq {α β a : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : Tangent n) (hA : ∀i,‖A i‖≤a) (B C : HistoryTangent n j) :
    (fderiv ℝ (fderiv ℝ (coordinateScore n j β α V A)) 0 B C)^2≤
      (134*β*factorThirdBudget*a*twoLayerBudget)^2*
        ‖noiseRows n j α V B‖^2*‖noiseRows n j α V C‖^2 :=by
  cases j with
  | succ j=>exact coordinateScore_second_kinetic_sq_succ hα hα8 hβ ha n j V hV A hA B C
  | zero=>
    have hs:=score_second_eq_third (fixedChartCost n 0 β α V) (contDiff_fixedChartCost n 0 β α V)
      0 (currentLift n 0 A) B C
    change fderiv ℝ (fderiv ℝ (coordinateScore n 0 β α V A)) 0 B C=_ at hs
    rw [hs]
    have hb:=cost_zero_third_mass_sq n (by linarith : 0≤α) hα8 hβ ha V hV
      (currentLift n 0 A) B C (currentLift_bound n 0 A ha hA)
    have hB:=coarsest_mass_kinetic hα n 0 V hV B
    have hC:=coarsest_mass_kinetic hα n 0 V hV C
    change mass B≤_ at hB
    change mass C≤_ at hC
    have hmC : 0≤mass C:=sum_nonneg (fun _ _=>sq_nonneg _)
    have hp:=mul_le_mul hB hC hmC (mul_nonneg twoLayerBudget_pos.le (sq_nonneg _))
    have hh:=mul_le_mul_of_nonneg_left hp (sq_nonneg (134*β*factorThirdBudget*a))
    exact hb.trans (by nlinarith only [hh])

/-- The actual unshifted selected-current score under its unchanged complementary law. -/
lemma selected_score_second_kinetic_sq {α β a : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S→Vector) (hA : ∀i,‖A i‖≤a) (B C : Complement n j S→Vector) :
    (fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B C)^2≤
      (134*β*factorThirdBudget*a*twoLayerBudget)^2*
        ‖noiseRows n j α 1 (complementL S B)‖^2*‖noiseRows n j α 1 (complementL S C)‖^2 :=by
  let D:=coarsestL n j (joinSelectedLinear S (A,0))
  have hD (i : RootIndex n) : ‖D i‖≤a:=by
    change ‖if h : coarsestIndex n j i∈S then A ⟨coarsestIndex n j i,h⟩ else (0 : Vector)‖≤a
    split_ifs
    · exact hA _
    · simpa using ha
  have he : compensatedScore n j β α S A 0=(coordinateScore n j β α 1 D)∘complementL S:=
    funext (selected_score_eq_coordinate n j β α S hS A)
  rw [he]
  have hc:=hessian_comp_linear_apply _ ((contDiff_coordinateScore n j β α 1 D).of_le (by simp))
    (complementL S) 0 B C
  change fderiv ℝ (fderiv ℝ ((coordinateScore n j β α 1 D) ∘ complementL S)) 0 B C=_ at hc
  rw [hc,map_zero]
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0:=by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,SU2WilsonAssembly.Periodic.potential_one]
  exact coordinateScore_second_kinetic_sq hα hα8 hβ ha n j 1 hflat D hD _ _

/-- Solve the actual coefficient equation and bound these same coefficients in kinetic energy. -/
lemma exists_bounded_current_correction {α β a : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S→Vector) (hA : ∀i,‖A i‖≤a) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀k B c,regularizedForm (fiberRawCost n j β α S)
        (axisField k (C k B)) (axisField k c)=
          -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)) ∧
      (∀k B,‖noiseRows n j α 1 (complementL S (axisField k (C k B)))‖^2≤
        (67*factorThirdBudget*a*twoLayerBudget)^2*‖noiseRows n j α 1 (complementL S B)‖^2) :=by
  let H:=fiberRawCost n j β α S
  let Q:=fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0
  let K:=regularizedForm H
  have hα0 : 0≤α:=by linarith
  have hβ0 : 0≤β:=by linarith
  have hPSD:=fiberRawCost_hessian_nonneg hα0 hβ0 n j S
  have hpos:=regularizedForm_pos H hPSD
  have hQ : ∀k (b c : Complement n j S→ℝ),Q (axisField k b) (axisField k c)=0:=
    compensatedScore_sameColour_hessian_zero n j β α S A 0
  choose C hC hzero using fun k=>exists_colour_correction K Q hpos hQ k
  refine ⟨C,hzero,hC,?_⟩
  intro k B
  let U:=axisField k (C k B)
  have hk : β*‖noiseRows n j α 1 (complementL S U)‖^2≤K U U:=by
    have hh:=(current_regularized_kinetic hα hβ0 n j S U).1
    have hm : 0≤mass U:=sum_nonneg (fun _ _=>sq_nonneg _)
    change _≤regularizedForm H U U
    linarith only [hh,hm]
  have hf:=hC k B (C k B)
  change K U U= -(1/2:ℝ)*Q B U at hf
  have hb:=selected_score_second_kinetic_sq hα hα8 hβ ha n j S hS A hA B U
  change (Q B U)^2≤_ at hb
  have heq : (134*β*factorThirdBudget*a*twoLayerBudget)^2=
      4*β^2*(67*factorThirdBudget*a*twoLayerBudget)^2:=by ring
  rw [heq] at hb
  exact force_energy_bound (by linarith : 0<β) (sq_nonneg _) (sq_nonneg _) hk hf hb

/-- The same bounded coefficients cancel the full quadratic score jet and preserve zero mean. -/
theorem bounded_current_score_normalForm {α β a : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S→Vector) (hA : ∀i,‖A i‖≤a) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀k B,‖noiseRows n j α 1 (complementL S (axisField k (C k B)))‖^2≤
        (67*factorThirdBudget*a*twoLayerBudget)^2*‖noiseRows n j α 1 (complementL S B)‖^2) ∧
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0+
        quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 ∧
      (∫B,(compensatedScore n j β α S A 0+quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 :=by
  obtain ⟨C,hzero,hC,hbound⟩:=exists_bounded_current_correction hα hα8 hβ ha n j S hS A hA
  let H:=fiberRawCost n j β α S
  let f:=compensatedScore n j β α S A 0
  have hH:=contDiff_fiberRawCost n j β α S
  have hf:=contDiff_compensatedScore_all n j β α S A 0
  have h2 : ContDiff ℝ 2 H:=hH.of_le (by simp)
  have hj (B : Complement n j S→Vector):=quadraticCorrection_jets H hH
    (fiberRawCost_first_zero (by linarith : 0≤α) (by linarith : 0≤β) n j S) C hzero B
  refine ⟨C,hzero,hbound,(hj 0).1,(hj 0).2.1,?_,current_corrected_score_mean_zero n j β α S A 0 C⟩
  apply hessian_zero_of_diagonal _ ((hf.add (contDiff_quadraticCorrection H hH C)).of_le (by simp))
  intro B
  have he:=quadratic_correction_balance (regularizedForm H) (fderiv ℝ (fderiv ℝ f) 0)
    (regularizedForm_symm H h2) (regularizedForm_orthogonal_axes H h2 (fiberRawCost_halfTurn n j β α S)) C hC B
  change fderiv ℝ (fderiv ℝ (fun x=>f x+quadraticCorrection H C x)) 0 B B=0
  rw [hessian_add _ _ (hf.of_le (by simp)) ((contDiff_quadraticCorrection H hH C).of_le (by simp)),(hj B).2.2]
  change fderiv ℝ (fderiv ℝ f) 0 B B+2*(∑k,regularizedForm H B (axisField k (C k B)))=0
  rw [he]
  ring


end Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreForcing
