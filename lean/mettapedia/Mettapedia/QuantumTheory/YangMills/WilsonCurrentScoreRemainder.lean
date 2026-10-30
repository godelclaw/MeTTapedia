/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreForcing
import Mettapedia.Analysis.DirectionalTaylor

/-!
# Source-local cubic remainders for actual Wilson history scores

Every normalized history factor sees at most two adjacent independent root
layers. Its genuine fourth chart derivative is bounded by `2*beta*F4` on
root coordinates of norm at most 1/66. The constant F4 is explicit and is
chosen before volume, depth, retained field and rotation frames. The
normalized radial fourth cumulant keeps all three covariance pairings.

For any selected root set S, each root enters at most 67 factors and the
existing interaction collar has cardinality at most 2212*card(S). Local
source derivatives vanish outside the touching factors. Thus the actual
selected score with zero complementary shift, at the identity reference,
has quadratic Taylor remainder R satisfying

`abs(R B) <= (67/3)*beta*F4*a*sum_(i in collar(S)) norm(B_i)^3`,

for frames of norm at most a, 0<=alpha<=8, beta>=1. Only the complementary
coordinates in that collar must have norm at most 1/66; every other history
coordinate is unrestricted. No chart conditioning replaces the actual law.
The constant, linear and full mixed quadratic score terms remain explicit.

At collar radius p/sqrt(beta), with beta>=(66*p)^2, the bound is
`(148204/3)*F4*a*p^3/sqrt(beta)*card(S)`. The separate thermal-window theorem
retains the raw history coupling beta and the chart scale b: beta<=2*b
gives the same bound with coefficient 296408/3 and denominator sqrt(b).
The history kernels still have common parameters beta,alpha.

For an actual Haar correction, its residual
`U_C B+(1/2)*D2(score)(0)[B,B]` is kept explicitly. The local raw-score
estimate does not bound that term or its moments under the full generated
law. Squaring a pointwise cardinality bound does not give an extensive
variance bound. It supplies no actual kinetic-relative q, signed reserve
or RG gain.
Gauge/chart conversion from physical good-field sectors, curved or winding
correction forms, normalized bad-region interfaces and observable decay
remain additional obligations. No all-order estimate follows from the
fourth-order bound. These are root-chart Frechet derivatives; the
ordered cycle-Lie response dictionary is a separate obligation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreRemainder
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedHessian SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian WilsonCumulantVariance
open SU2WilsonAveragedPaths SU2WilsonAveragedKernel SU2WilsonAveragedEntropy SU2WilsonAveragedClassical
open WilsonCumulantVariance.SU2Radial SU2WilsonAveragedRegional SU2WilsonAveragedSmallFieldVariance
open WilsonConditionalKinetic WilsonConditionalThird WilsonCurrentScoreForcing
open WilsonConditionalCenter (logFactor logFactor_depends hamiltonian_eq_factors hamiltonian)

open SU2WilsonAveragedHaarHistory SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedFixedRoot
open WilsonBoundaryScoreForcing WilsonHaarCompensation SU2WilsonAveragedRootedHistory SU2WilsonAveragedLaplace

def normFourthBudget : ℝ:=98304
lemma normFourthBudget_one_le : 1≤normFourthBudget:=by norm_num [normFourthBudget]
lemma norm_fourth_budget (k : ℕ) (hk : k≤4) (q : ℍ)
    (hhalf : (1/2:ℝ)≤‖q‖) (hone : ‖q‖≤1) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ=>‖a‖) q‖≤normFourthBudget:=
  Mettapedia.Analysis.HilbertNormJets.norm_jet_annulus_four q hhalf hone k hk

def radialFourthBudget : ℝ:=radialJetBudget+16*thermalFourthConstant
lemma radialFourthBudget_pos : 0<radialFourthBudget :=by
  unfold radialFourthBudget thermalFourthConstant
  positivity [radialJetBudget_pos]

lemma radial_fourth_budget {s r : ℝ} (hs : 0≤s) (hhalf : (1/2:ℝ)≤r) (hone : r≤1)
    (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (radialRemainder s) r‖≤radialFourthBudget :=by
  have hC : 0≤thermalFourthConstant:=by unfold thermalFourthConstant;positivity
  by_cases h3 : k≤3
  · exact (radial_jet_bound hs hhalf hone k h3).trans (by unfold radialFourthBudget;linarith)
  · have he : k=4:=by omega
    subst k
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp only [iteratedDeriv_succ',iteratedDeriv_zero,Real.norm_eq_abs]
    exact (abs_fourthDeriv_radialRemainder_uniform_le_half hs hhalf).trans
      (by unfold radialFourthBudget;linarith only [radialJetBudget_pos])

lemma radial_norm_fourth_budget {s : ℝ} (hs : 0≤s) (q : ℍ)
    (hhalf : (1/2:ℝ)≤‖q‖) (hone : ‖q‖≤1) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ=>radialRemainder s ‖a‖) q‖≤
      (k.factorial : ℝ)*radialFourthBudget*normFourthBudget^k :=by
  let S : Set ℍ:={q | q≠0}
  have hS : IsOpen S:=isClosed_singleton.isOpen_compl
  have hq : q∈S:=by intro hz;rw [hz,norm_zero] at hhalf;linarith
  have hf : ContDiffOn ℝ ω (fun a : ℍ=>‖a‖) S:=by
    intro a ha;exact (contDiffAt_norm ℝ ha).contDiffWithinAt
  have hh:=norm_iteratedFDerivWithin_comp_le (analytic_radialRemainder s).contDiffOn hf
    (by simp : (k:ℕ∞ω)≤ω) uniqueDiffOn_univ hS.uniqueDiffOn (mapsTo_univ _ _) hq
    (fun i hi=>by
      rw [iteratedFDerivWithin_univ]
      exact radial_fourth_budget hs hhalf hone i (hi.trans hk))
    (fun i _ hi=>by
      rw [iteratedFDerivWithin_of_isOpen i hS hq]
      exact (norm_fourth_budget i (hi.trans hk) q hhalf hone).trans
        (le_self_pow₀ normFourthBudget_one_le (by omega)))
  rw [iteratedFDerivWithin_of_isOpen k hS hq] at hh
  exact hh

def kernelFourthBudget : ℝ:=2*normFourthBudget+24*radialFourthBudget*normFourthBudget^4
lemma kernelFourthBudget_pos : 0<kernelFourthBudget :=by
  unfold kernelFourthBudget normFourthBudget
  positivity [radialFourthBudget_pos]

lemma radial_norm_fourth_uniform {s : ℝ} (hs : 0≤s) (q : ℍ)
    (hhalf : (1/2:ℝ)≤‖q‖) (hone : ‖q‖≤1) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ=>radialRemainder s ‖a‖) q‖≤
      24*radialFourthBudget*normFourthBudget^4 :=by
  apply (radial_norm_fourth_budget hs q hhalf hone k hk).trans
  have hf : (k.factorial : ℝ)≤24:=by exact_mod_cast (Nat.factorial_le hk : k.factorial≤(4:ℕ).factorial)
  have hp : normFourthBudget^k≤normFourthBudget^4:=pow_le_pow_right₀ normFourthBudget_one_le hk
  exact mul_le_mul (mul_le_mul_of_nonneg_right hf radialFourthBudget_pos.le) hp
    (pow_nonneg (by linarith only [normFourthBudget_one_le]) _)
    (by positivity [radialFourthBudget_pos])

lemma pairing_fourth_budget (v : SU2) (q : ℍ) (hone : ‖q‖≤1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ=>pairing v a) q‖≤1 :=by
  let L : ℍ→L[ℝ] ℝ:=innerSL ℝ (quaternion v)
  change ‖iteratedFDeriv ℝ k (L : ℍ→ℝ) q‖≤1
  exact Mettapedia.Analysis.HilbertNormJets.linear_jet_le_one L (by simp [L]) q hone k

lemma kernel_fourth_budget {s : ℝ} (hs : 0≤s) (v : SU2) (q : ℍ)
    (hhalf : (1/2:ℝ)≤‖q‖) (hone : ‖q‖≤1) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ=>relativeKernelCost s a v) q‖≤
      (s+1)*kernelFourthBudget :=by
  have hq0 : q≠0:=by intro h;rw [h,norm_zero] at hhalf;linarith
  have hn : ContDiffAt ℝ ω (fun a : ℍ=>‖a‖) q:=contDiffAt_norm ℝ hq0
  have hp : ContDiffAt ℝ ω (fun a : ℍ=>pairing v a) q:=
    (innerSL ℝ (quaternion v)).contDiff.contDiffAt
  have hr : ContDiffAt ℝ ω (fun a : ℍ=>radialRemainder s ‖a‖) q:=
    (analytic_radialRemainder s).contDiffAt.comp q hn
  have he : (fun a : ℍ=>relativeKernelCost s a v)=
      fun a=>s*(‖a‖-pairing v a)+radialRemainder s ‖a‖:=funext (fun a=>relativeKernelCost_eq s a v)
  rw [he]
  change ‖iteratedFDeriv ℝ k ((fun a : ℍ=>s*(‖a‖-pairing v a))+
    (fun a=>radialRemainder s ‖a‖)) q‖≤_
  have hscale : ContDiffAt ℝ ω (fun a : ℍ=>s*(‖a‖-pairing v a)) q:=contDiffAt_const.mul (hn.sub hp)
  rw [iteratedFDeriv_add_apply (hscale.of_le (by simp)) (hr.of_le (by simp))]
  have hsm : iteratedFDeriv ℝ k (fun a : ℍ=>s*(‖a‖-pairing v a)) q=
      s • iteratedFDeriv ℝ k (fun a : ℍ=>‖a‖-pairing v a) q:=by
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a:=s) ((hn.sub hp).of_le (by simp))
  rw [hsm]
  have hd:=norm_sub_le (iteratedFDeriv ℝ k (fun a : ℍ=>‖a‖) q)
    (iteratedFDeriv ℝ k (fun a : ℍ=>pairing v a) q)
  have hc : ‖iteratedFDeriv ℝ k (fun a : ℍ=>‖a‖-pairing v a) q‖≤normFourthBudget+1:=by
    change ‖iteratedFDeriv ℝ k ((fun a : ℍ=>‖a‖)-(fun a=>pairing v a)) q‖≤_
    rw [iteratedFDeriv_sub_apply (hn.of_le (by simp)) (hp.of_le (by simp))]
    exact hd.trans (add_le_add (norm_fourth_budget k hk q hhalf hone) (pairing_fourth_budget v q hone k))
  have ht:=norm_add_le (s • iteratedFDeriv ℝ k (fun a : ℍ=>‖a‖-pairing v a) q)
    (iteratedFDeriv ℝ k (fun a : ℍ=>radialRemainder s ‖a‖) q)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at ht
  have hb:=add_le_add (mul_le_mul_of_nonneg_left hc hs) (radial_norm_fourth_uniform hs q hhalf hone k hk)
  apply (ht.trans hb).trans
  unfold kernelFourthBudget
  have hM:=normFourthBudget_one_le
  have hR:=radialFourthBudget_pos
  nlinarith only [hM,hR,hs,mul_nonneg hs (mul_nonneg hR.le (pow_nonneg (by linarith only [hM]) 4))]

def factorFourthBudget : ℝ:=65536+279936*kernelFourthBudget
lemma factorFourthBudget_pos : 0<factorFourthBudget:=by
  unfold factorFourthBudget;positivity [kernelFourthBudget_pos]

lemma factor_fourth_bound (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (hmean : ∀l,(1/2:ℝ)≤‖mean (rootedChart n V B) l‖) (f : FactorIndex n 0) :
    ‖iteratedFDeriv ℝ 4 (logFactor n β α V f) B‖≤β*factorFourthBudget :=by
  have hβ0 : 0≤β:=by linarith
  cases f with
  | inl p=>
    have he : logFactor n β α V (.inl p)=β • (logFactor n 1 α V (.inl p)):=by
      funext Y
      simp only [logFactor,factorValue,Pi.smul_apply,smul_eq_mul,one_mul]
    rw [he,iteratedFDeriv_const_smul_apply ((analytic_logFactor n 1 α V (.inl p)).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ0]
    have hb:=finePlaquetteMark_jet_bound n V B hB p 4 (by decide)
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
      (contDiff_mean_rootedChart n V l) (by simp : (4:ℕ∞ω)≤ω) B
      (fun i hi=>kernel_fourth_budget hs (V l) _ (hmean l) (norm_mean_le _ l) i hi)
      (fun i _ _=>rooted_mean_jet_bound n V B hB l i)
    change ‖iteratedFDeriv ℝ 4 (logFactor n β α V (.inr l)) B‖≤_ at hh
    apply hh.trans
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      one_mul,pow_succ,pow_zero]
    unfold factorFourthBudget
    have hs8:=mul_le_mul_of_nonneg_right hα8 hβ0
    have he:=mul_nonneg (by linarith only [hβ,hs8] : 0≤9*β-(α*β+1)) kernelFourthBudget_pos.le
    nlinarith only [he,hβ0]


open SU2WilsonJets Mettapedia.Analysis.DirectionalTaylor
lemma jet_comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F→ℍ) {M : ℝ} (X : E)
    (L : E→L[ℝ] F) (hL : ‖L‖≤1) (hf : JetBoundAt f (L X) M) :
    JetBoundAt (f ∘ L) X M :=
  ⟨hf.1.comp L.contDiff,fun k=>(norm_jet_comp_linear_le f hf.1 L hL X k).trans (hf.2 k)⟩


lemma new_kernel_fourth_bound (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (X : HistoryTangent n 1) (hX : ∀i,‖X i‖≤(1/66:ℝ))
    (l : Link 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 4 (fun B : HistoryTangent n 1=>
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
  have hb:=factor_fourth_bound (doubleIndex n) hα0 hα8 hβ R (topL n 1 X)
    (fun i=>(htop i).trans (by norm_num)) (fun e=>rooted_mean_half _ R _ htop e) (.inr l)
  have hbase:=norm_jet_comp_linear_le (logFactor (doubleIndex n) β α R (.inr l))
    (analytic_logFactor _ _ _ _ _) (topL n 1) (norm_topL_le n 1) X 4
  have hpair:=inner_jet_at v M X (by norm_num) (by norm_num) hv hM 4
  have hconst:=inner_jet_at w M X (by norm_num) (by norm_num) hw hM 4
  let f : HistoryTangent n 1→ℝ:=(logFactor (doubleIndex n) β α R (.inr l))∘topL n 1
  let d : HistoryTangent n 1→ℝ:=fun B=>⟪v B,M B⟫_ℝ-⟪w B,M B⟫_ℝ
  have hd : ContDiff ℝ ω d:= (hv.1.inner ℝ hM.1).sub (hw.1.inner ℝ hM.1)
  have hfn : ContDiff ℝ ω f:= (analytic_logFactor _ _ _ _ _).comp (topL n 1).contDiff
  have he : (fun B : HistoryTangent n 1=>kernelFactor n (α*β) 1 V (.inr l) (fun i=>expChart (B i)))=
      f-(α*β) • d :=by
    funext B
    exact relativeKernelCost_change_retained (α*β) (M B) (rootedChart n V (olderL n 0 B) l) (R l)
  rw [he]
  rw [iteratedFDeriv_sub_apply (i:=4) (f:=f) (g:=(α*β) • d)
    (hfn.of_le (by simp)).contDiffAt
    (((contDiff_const : ContDiff ℝ ω (fun _ : HistoryTangent n 1=>(α*β))).smul hd).of_le (by simp)).contDiffAt]
  rw [iteratedFDeriv_const_smul_apply (hd.of_le (by simp)).contDiffAt]
  have hD : ‖iteratedFDeriv ℝ 4 d X‖≤7857 :=by
    change ‖iteratedFDeriv ℝ 4 ((fun B=>⟪v B,M B⟫_ℝ)-(fun B=>⟪w B,M B⟫_ℝ)) X‖≤7857
    rw [iteratedFDeriv_sub_apply (i:=4) ((hv.1.inner ℝ hM.1).of_le (by simp)).contDiffAt
      ((hw.1.inner ℝ hM.1).of_le (by simp)).contDiffAt]
    have ht:=norm_sub_le (iteratedFDeriv ℝ 4 (fun B=>⟪v B,M B⟫_ℝ) X)
      (iteratedFDeriv ℝ 4 (fun B=>⟪w B,M B⟫_ℝ) X)
    norm_num at hpair hconst
    linarith only [ht,hpair,hconst]
  have hn:=norm_sub_le (iteratedFDeriv ℝ 4 f X) ((α*β) • iteratedFDeriv ℝ 4 d X)
  have hβ0 : 0≤β:=by linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα0 hβ0)] at hn
  have hs:=mul_le_mul_of_nonneg_right hα8 hβ0
  have hp:=mul_le_mul_of_nonneg_left hD (mul_nonneg hα0 hβ0)
  have hBudget : 62856≤factorFourthBudget:=by
    unfold factorFourthBudget
    nlinarith only [kernelFourthBudget_pos]
  have hb0 : ‖iteratedFDeriv ℝ 4 f X‖≤β*factorFourthBudget:=hbase.trans hb
  nlinarith only [hn,hb0,hp,hs,hβ0,mul_nonneg hβ0 (sub_nonneg.mpr hBudget)]


/-- The two adjacent root layers seen by the newest primitive kernel factor. -/
def lastPairL (n j : ℕ) : HistoryTangent n (j+1)→L[ℝ] HistoryTangent (scaleIndex n j) 1:=
  LinearMap.toContinuousLinearMap
    {toFun:=fun B=>Sum.elim (topL n j (olderL n j B)) (topL n (j+1) B)
     map_add':=by intro B C;funext i;cases i <;> simp
     map_smul':=by intro t B;funext i;cases i <;> simp}

lemma contraction_of_norm_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E→L[ℝ] F) (hL : ‖L‖≤1) (X : E) :
    ‖L X‖≤‖X‖ :=
  (L.le_opNorm X).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg X)).trans_eq (one_mul _))

lemma norm_lastPairL_le (n j : ℕ) : ‖lastPairL n j‖≤1 :=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr
  intro i
  cases i with
  | inl i=>
    exact (norm_le_pi_norm (topL n j (olderL n j B)) i).trans
      ((contraction_of_norm_le_one (topL n j) (norm_topL_le n j) _).trans
        (contraction_of_norm_le_one (olderL n j) (norm_olderL_le n j) B))
  | inr i=>
    exact (norm_le_pi_norm (topL n (j+1) B) i).trans
      (contraction_of_norm_le_one (topL n (j+1)) (norm_topL_le n (j+1)) B)

lemma proj_chart_small {I K : Type*} [Fintype I] [Fintype K]
    (L : (I→Vector)→L[ℝ] (K→Vector)) (hL : ‖L‖≤1) (X : I→Vector)
    (hX : ∀i,‖X i‖≤(1/66:ℝ)) : ∀i,‖L X i‖≤(1/66:ℝ) :=by
  intro i
  exact (norm_le_pi_norm (L X) i).trans
    ((contraction_of_norm_le_one L hL X).trans ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr hX))

lemma fine_factor_top (n j : ℕ) (β α : ℝ) (V : Field n)
    (p : Plaquette 4 (scaleIndex n (j+1))) :
    chartFactor n j β α V (.inl p)=
      (logFactor (scaleIndex n j) β α (referenceFamily n V j) (.inl p)) ∘ topL n j :=by
  funext B
  change β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (finestField n j (fixedChart n j V B))=
    β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p
      (rootedChart (scaleIndex n j) (referenceFamily n V j) (topL n j B))
  rw [finest_fixedChart_top]

lemma older_kernel_factor (n j : ℕ) (β α : ℝ) (V : Field n) (k : KernelIndex n j) :
    chartFactor n (j+1) β α V (.inr (.inl k))=(chartFactor n j β α V (.inr k)) ∘ olderL n j :=rfl

lemma new_kernel_pair (n j : ℕ) (β α : ℝ) (V : Field n)
    (l : Link 4 (scaleIndex n (j+1))) :
    chartFactor n (j+1) β α V (.inr (.inr l))=
      (chartFactor (scaleIndex n j) 1 β α (referenceFamily n V j) (.inr (.inr l))) ∘ lastPairL n j :=by
  funext B
  change relativeKernelCost (α*β)
    (mean (rootedChart (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (topL n (j+1) B)) l)
    (finestField n j (fixedChart n j V (olderL n j B)) l)=
    relativeKernelCost (α*β)
      (mean (rootedChart (doubleIndex (scaleIndex n j))
        (referenceLift (referenceFamily n V j)) (topL (scaleIndex n j) 1 (lastPairL n j B))) l)
      (rootedChart (scaleIndex n j) (referenceFamily n V j)
        (olderL (scaleIndex n j) 0 (lastPairL n j B)) l)
  rw [finest_fixedChart_top]
  rfl

lemma analytic_chartFactor (n : ℕ) : ∀j (β α : ℝ) (V : Field n) (f : FactorIndex n j),
    ContDiff ℝ ω (chartFactor n j β α V f) :=by
  intro j
  induction j with
  | zero=>intro β α V f;exact analytic_logFactor n β α V f
  | succ j ih=>
    intro β α V f
    cases f with
    | inl p=>
      rw [fine_factor_top]
      exact (analytic_logFactor _ _ _ _ _).comp (topL n (j+1)).contDiff
    | inr k=>cases k with
      | inl k=>rw [older_kernel_factor];exact (ih β α V (.inr k)).comp (olderL n j).contDiff
      | inr l=>
        rw [new_kernel_pair]
        exact (analytic_chartFactor_one _ β α _ (.inr (.inr l))).comp (lastPairL n j).contDiff

/-- A genuine normalized factor has a depth-independent fourth jet on the root chart. -/
lemma chartFactor_fourth_bound (n : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) :
    ∀j (V : Field n) (X : HistoryTangent n j) (_hX : ∀i,‖X i‖≤(1/66:ℝ)) (f : FactorIndex n j),
    ‖iteratedFDeriv ℝ 4 (chartFactor n j β α V f) X‖≤2*β*factorFourthBudget :=by
  intro j
  induction j with
  | zero=>
    intro V X hX f
    have hb:=factor_fourth_bound n hα0 hα8 hβ V X (fun i=>(hX i).trans (by norm_num))
      (fun e=>rooted_mean_half n V X hX e) f
    exact hb.trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorFourthBudget_pos.le])
  | succ j ih=>
    intro V X hX f
    cases f with
    | inl p=>
      rw [fine_factor_top]
      have hc:=norm_jet_comp_linear_le (logFactor (scaleIndex n (j+1)) β α (referenceFamily n V (j+1)) (.inl p))
        (analytic_logFactor _ _ _ _ _) (topL n (j+1)) (norm_topL_le n (j+1)) X 4
      have hx:=proj_chart_small (topL n (j+1)) (norm_topL_le n (j+1)) X hX
      have hb:=factor_fourth_bound _ hα0 hα8 hβ (referenceFamily n V (j+1)) (topL n (j+1) X)
        (fun i=>(hx i).trans (by norm_num)) (fun e=>rooted_mean_half _ _ _ hx e) (.inl p)
      exact (hc.trans hb).trans (by nlinarith only [mul_nonneg (by linarith : 0≤β) factorFourthBudget_pos.le])
    | inr k=>cases k with
      | inl k=>
        rw [older_kernel_factor]
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor n j β α V (.inr k))
          (olderL n j) (norm_olderL_le n j) X 4).trans
          (ih V (olderL n j X) (proj_chart_small (olderL n j) (norm_olderL_le n j) X hX) (.inr k))
      | inr l=>
        rw [new_kernel_pair]
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor_one _ β α _ (.inr (.inr l)))
          (lastPairL n j) (norm_lastPairL_le n j) X 4).trans
          (new_kernel_fourth_bound _ hα0 hα8 hβ _ _ (proj_chart_small (lastPairL n j) (norm_lastPairL_le n j) X hX) l)

lemma mask_cube {I : Type*} [Fintype I] (S : Finset I) (B : I→Vector) :
    ‖mask S B‖^3≤∑i∈S,‖B i‖^3 :=by
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi,hmax⟩:=Finset.exists_mem_eq_sup S hS (fun k=>‖B k‖₊)
    have hnorm : ‖mask S B‖≤‖B i‖:=by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro k
      rw [mask_apply]
      split_ifs with hk
      · have h : ‖B k‖₊≤‖B i‖₊:=by
          rw [←hmax]
          exact Finset.le_sup (f:=fun k : I=>‖B k‖₊) hk
        exact_mod_cast h
      · simp only [norm_zero];exact norm_nonneg _
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 3).trans
      (Finset.single_le_sum (fun k (_ : k∈S)=>pow_nonneg (norm_nonneg (B k)) 3) hi)
  · have he : S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
    rw [he]
    have hz : mask (∅ : Finset I) B=0:=by ext i;simp [mask_apply]
    simp only [hz,norm_zero,zero_pow (by decide : (3:ℕ)≠0),sum_empty]
    exact le_rfl

lemma masked_chart_small (n j : ℕ) (S : Finset (NoiseIndex n j))
    (X : HistoryTangent n j) (hX : ∀i∈S,‖X i‖≤(1/66:ℝ)) :
    ∀i,‖mask S X i‖≤(1/66:ℝ) :=by
  intro i
  rw [mask_apply]
  split_ifs with hi
  · exact hX i hi
  · norm_num

lemma factor_fourth_local (n j : ℕ) {α β a : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (V : Field n) (f : FactorIndex n j) (X U D : HistoryTangent n j)
    (hX : ∀i∈factorSupport n j f,‖X i‖≤(1/66:ℝ)) (hD : ∀i,‖D i‖≤a) :
    |iteratedFDeriv ℝ 4 (chartFactor n j β α V f) X ![U,U,U,D]|≤
      2*β*factorFourthBudget*a*(∑i∈factorSupport n j f,‖U i‖^3) :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α V f
  have hf:=analytic_chartFactor n j β α V f
  have hd:=P.iteratedFDeriv_comp_right hf X (by simp : (4:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 4 (F ∘ P) X=_ at hd
  rw [←chartFactor_project n j β α V f] at hd
  change |iteratedFDeriv ℝ 4 F X ![U,U,U,D]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 4 F (P X)).le_opNorm (fun i : Fin 4=>P (![U,U,U,D] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at hh
  have hb:=chartFactor_fourth_bound n hα0 hα8 hβ j V (P X) (masked_chart_small n j _ X hX) f
  change ‖iteratedFDeriv ℝ 4 F (P X)‖≤_ at hb
  have hp:=norm_mask_le (factorSupport n j f) ha D hD
  change ‖P D‖≤a at hp
  have hpay:=mul_le_mul hb hp (norm_nonneg (P D))
    (mul_nonneg (by linarith : (0:ℝ)≤2*β) factorFourthBudget_pos.le)
  have hc:=mask_cube (factorSupport n j f) U
  change ‖P U‖^3≤_ at hc
  have hmul:=mul_le_mul hpay hc (pow_nonneg (norm_nonneg (P U)) 3)
    (by positivity [factorFourthBudget_pos] : 0≤2*β*factorFourthBudget*a)
  exact hh.trans (by nlinarith only [hmul])

lemma factor_fourth_zero_off_touching (n j : ℕ) (β α : ℝ)
    (V : Field n) (S : Finset (NoiseIndex n j)) (f : FactorIndex n j)
    (hf : f∉touching n j S) (X U D : HistoryTangent n j)
    (hD : ∀i,i∉S→D i=0) :
    iteratedFDeriv ℝ 4 (chartFactor n j β α V f) X ![U,U,U,D]=0 :=by
  let P:=mask (factorSupport n j f)
  let F:=chartFactor n j β α V f
  have hP : P D=0:=by
    funext i
    rw [mask_apply]
    split_ifs with hi
    · apply hD
      intro hiS
      exact hf (mem_filter.mpr ⟨mem_univ _,⟨i,mem_inter.mpr ⟨hi,hiS⟩⟩⟩)
    · rfl
  have hd:=P.iteratedFDeriv_comp_right (analytic_chartFactor n j β α V f) X (by simp : (4:ℕ∞ω)≤ω)
  change iteratedFDeriv ℝ 4 (F ∘ P) X=_ at hd
  rw [←chartFactor_project n j β α V f] at hd
  change iteratedFDeriv ℝ 4 F X ![U,U,U,D]=0
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply ContinuousMultilinearMap.map_coord_zero _ (3 : Fin 4)
  simpa only [Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] using hP

/-- A selected fourth response only needs regularity on its interaction collar. -/
lemma cost_fourth_source_collar (n j : ℕ) {α β a : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (V : Field n) (S : Finset (NoiseIndex n j)) (X U D : HistoryTangent n j)
    (hX : ∀i∈collar n j S,‖X i‖≤(1/66:ℝ))
    (hD : ∀i,‖D i‖≤a) (hDoff : ∀i,i∉S→D i=0) :
    |iteratedFDeriv ℝ 4 (fixedChartCost n j β α V) X ![U,U,U,D]|≤
      134*β*factorFourthBudget*a*(∑i∈collar n j S,‖U i‖^3) :=by
  let w : NoiseIndex n j→ℝ:=fun i=>if i∈collar n j S then ‖U i‖^3 else 0
  have hw (i : NoiseIndex n j) : 0≤w i:=by dsimp [w];split_ifs <;> positivity
  have hfact (f : FactorIndex n j) :
      |iteratedFDeriv ℝ 4 (chartFactor n j β α V f) X ![U,U,U,D]|≤
        (2*β*factorFourthBudget*a)*(∑i∈factorSupport n j f,w i) :=by
    by_cases hf : f∈touching n j S
    · have hb:=factor_fourth_local n j hα0 hα8 hβ ha V f X U D
        (fun i hi=>hX i (factor_subset_collar n j S f hf hi)) hD
      have he : (∑i∈factorSupport n j f,w i)=∑i∈factorSupport n j f,‖U i‖^3:=by
        apply sum_congr rfl
        intro i hi
        simp only [w,ite_eq_left (factor_subset_collar n j S f hf hi)]
      rw [he]
      exact hb
    · rw [factor_fourth_zero_off_touching n j β α V S f hf X U D hDoff,abs_zero]
      exact mul_nonneg (by positivity [factorFourthBudget_pos]) (sum_nonneg (fun i _=>hw i))
  have he : fixedChartCost n j β α V=fun Y=>∑f : FactorIndex n j,chartFactor n j β α V f Y:=by
    funext Y;exact fixedCost_eq_sum_factorValue n j β α V (fun i=>expChart (Y i))
  have hsum : iteratedFDeriv ℝ 4 (fixedChartCost n j β α V) X ![U,U,U,D]=
      ∑f : FactorIndex n j,iteratedFDeriv ℝ 4 (chartFactor n j β α V f) X ![U,U,U,D]:=by
    rw [he,iteratedFDeriv_fun_sum_apply
      (fun f _=>(analytic_chartFactor n j β α V f).contDiffAt.of_le (by simp))]
    exact _root_.sum_apply _ _ _
  have hsumabs : |iteratedFDeriv ℝ 4 (fixedChartCost n j β α V) X ![U,U,U,D]|≤
      (2*β*factorFourthBudget*a)*(∑f : FactorIndex n j,∑i∈factorSupport n j f,w i):=by
    rw [hsum,Finset.mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun f _=>hfact f))
  have hinc:=mul_le_mul_of_nonneg_left (factor_support_sum_all n j w hw)
    (by positivity [factorFourthBudget_pos] : 0≤2*β*factorFourthBudget*a)
  have hwSum : (∑i,w i)=∑i∈collar n j S,‖U i‖^3:=by simp [w]
  rw [hwSum] at hinc
  exact hsumabs.trans (by nlinarith only [hinc])

lemma score_jet_cost_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E→ℝ) (hH : ContDiff ℝ ω H) (X D : E) (k : ℕ) (m : Fin k→E) :
    iteratedFDeriv ℝ k (fun Y=>fderiv ℝ H Y D) X m=
      iteratedFDeriv ℝ (k+1) H X (Fin.snoc m D) :=by
  rw [iteratedFDeriv_clm_apply_const_apply (hH.fderiv_right (by simp)) (by simp : (k:ℕ∞ω)≤ω)]
  have hh:=iteratedFDeriv_succ_apply_right (𝕜:=ℝ) (f:=H) (x:=X) (Fin.snoc m D)
  simpa only [Fin.init_snoc,Fin.snoc_last] using hh.symm

open WilsonCurrentScoreNormalForm WilsonCurrentWard
open Mettapedia.ProbabilityTheory.LocalConvexity Mettapedia.ProbabilityTheory.LogConcave

/-- The actual raw score after its true constant, linear and complete quadratic jets. -/
def selectedScoreRemainder (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (B : Complement n j S→Vector) : ℝ:=
  compensatedScore n j β α S A 0 B-compensatedScore n j β α S A 0 0-
    fderiv ℝ (compensatedScore n j β α S A 0) 0 B-
    (1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B B

/-- A local cubic remainder at every finite depth, with distant roots unrestricted. -/
theorem selected_score_cubic_remainder {α β a : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (hA : ∀i,‖A i‖≤a)
    (B : Complement n j S→Vector)
    (hB : ∀i∈collar n j S,‖complementL S B i‖≤(1/66:ℝ)) :
    |selectedScoreRemainder n j β α S A B|≤
      (67/3:ℝ)*β*factorFourthBudget*a*(∑i∈collar n j S,‖complementL S B i‖^3) :=by
  let H:=fixedChartCost n j β α 1
  let D:=joinSelectedLinear S (A,0)
  let U:=complementL S B
  let f : HistoryTangent n j→ℝ:=fun X=>fderiv ℝ H X D
  let K : ℝ:=134*β*factorFourthBudget*a*(∑i∈collar n j S,‖U i‖^3)
  have hH:=contDiff_fixedChartCost n j β α 1
  have hf : ContDiff ℝ ω f:=(hH.fderiv_right (by simp)).clm_apply contDiff_const
  have hD (i : NoiseIndex n j) : ‖D i‖≤a:=by
    change ‖if h : i∈S then A ⟨i,h⟩ else (0 : Vector)‖≤a
    split_ifs
    · exact hA _
    · simpa using ha
  have hDoff (i : NoiseIndex n j) (hi : i∉S) : D i=0:=by
    change (if h : i∈S then A ⟨i,h⟩ else (0 : Vector))=0
    simp only [dite_eq_right hi]
  have he : compensatedScore n j β α S A 0=f ∘ complementL S:=funext (selected_score_eq_raw n j β α S A)
  have hthird (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |iteratedFDeriv ℝ 3 (compensatedScore n j β α S A 0) (0+t • B) (fun _ : Fin 3=>B)|≤K :=by
    rw [zero_add,he]
    rw [(complementL S).iteratedFDeriv_comp_right hf (t • B) (by simp : (3:ℕ∞ω)≤ω),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [map_smul]
    change |iteratedFDeriv ℝ 3 (fun X=>fderiv ℝ H X D) (t • U) (fun _ : Fin 3=>U)|≤K
    rw [score_jet_cost_succ H hH]
    have hword : Fin.snoc (fun _ : Fin 3=>U) D=![U,U,U,D]:=by
      ext i;fin_cases i <;> rfl
    rw [hword]
    apply cost_fourth_source_collar n j hα0 hα8 hβ ha 1 S (t • U) U D _ hD hDoff
    intro i hi
    change ‖t • U i‖≤(1/66:ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have hh:=mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (U i))
    rw [one_mul] at hh
    exact hh.trans (hB i hi)
  have hK : 0≤K:=by dsimp [K];positivity [factorFourthBudget_pos]
  have hh:=cubic_taylor_remainder_le _ (contDiff_compensatedScore_all n j β α S A 0) 0 B hK hthird
  have heK : K/6=(67/3:ℝ)*β*factorFourthBudget*a*(∑i∈collar n j S,‖complementL S B i‖^3):=by
    dsimp [K,U];ring
  rw [heK] at hh
  simpa only [selectedScoreRemainder,zero_add] using hh

/-- Keep the genuine Haar correction residual explicit; its moments are not assumed. -/
theorem selected_corrected_remainder_bound {α β a : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (hA : ∀i,‖A i‖≤a)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (B : Complement n j S→Vector)
    (hB : ∀i∈collar n j S,‖complementL S B i‖≤(1/66:ℝ)) :
    |compensatedScore n j β α S A 0 B+quadraticCorrection (fiberRawCost n j β α S) C B-
      compensatedScore n j β α S A 0 0-fderiv ℝ (compensatedScore n j β α S A 0) 0 B|≤
      (67/3:ℝ)*β*factorFourthBudget*a*(∑i∈collar n j S,‖complementL S B i‖^3)+
      |quadraticCorrection (fiberRawCost n j β α S) C B+
        (1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B B| :=by
  have hh:=selected_score_cubic_remainder hα0 hα8 hβ ha n j S A hA B hB
  let f:=compensatedScore n j β α S A 0
  let U:=quadraticCorrection (fiberRawCost n j β α S) C
  let q:=(1/2:ℝ)*fderiv ℝ (fderiv ℝ f) 0 B B
  change |f B-f 0-fderiv ℝ f 0 B-q|≤_ at hh
  have he : f B+U B-f 0-fderiv ℝ f 0 B=(f B-f 0-fderiv ℝ f 0 B-q)+(U B+q):=by ring
  change |f B+U B-f 0-fderiv ℝ f 0 B|≤_
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hh le_rfl)

lemma selected_score_cubic_radius {α β a r : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a) (hr : 0≤r) (hr66 : r≤1/66)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (hA : ∀i,‖A i‖≤a)
    (B : Complement n j S→Vector) (hB : ∀i∈collar n j S,‖complementL S B i‖≤r) :
    |selectedScoreRemainder n j β α S A B|≤
      (148204/3:ℝ)*β*factorFourthBudget*a*r^3*(S.card:ℝ) :=by
  have hb:=selected_score_cubic_remainder hα0 hα8 hβ ha n j S A hA B (fun i hi=>(hB i hi).trans hr66)
  have hc : (∑i∈collar n j S,‖complementL S B i‖^3)≤(2212:ℝ)*(S.card:ℝ)*r^3:=by
    calc
      _≤∑_i∈collar n j S,r^3:=sum_le_sum (fun i hi=>pow_le_pow_left₀ (norm_nonneg _) (hB i hi) 3)
      _=((collar n j S).card:ℝ)*r^3:=by rw [sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast card_collar_le n j S) (pow_nonneg hr 3)
  have hm:=mul_le_mul_of_nonneg_left hc
    (by positivity [factorFourthBudget_pos] : 0≤(67/3:ℝ)*β*factorFourthBudget*a)
  exact hb.trans (by nlinarith only [hm])

lemma thermal_radius_le {β p : ℝ} (hβ : 0<β) (hp : 0≤p) (hfloor : (66*p)^2≤β) :
    p/Real.sqrt β≤(1/66:ℝ) :=by
  have hs : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  have ht : 66*p≤Real.sqrt β:=by
    apply (sq_le_sq₀ (by positivity : (0:ℝ)≤66*p) hs.le).mp
    rwa [Real.sq_sqrt hβ.le]
  apply (div_le_iff₀ hs).mpr
  nlinarith only [ht]

lemma thermal_cube_identity {β : ℝ} (hβ : 0<β) (p : ℝ) :
    β*(p/Real.sqrt β)^3=p^3/Real.sqrt β :=by
  have hs : Real.sqrt β≠0:=(Real.sqrt_pos.mpr hβ).ne'
  calc
    _=(Real.sqrt β)^2*(p/Real.sqrt β)^3:=by rw [Real.sq_sqrt hβ.le]
    _=_:=by field_simp [hs]

theorem selected_score_cubic_thermal {α β a p : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ha : 0≤a) (hp : 0≤p)
    (hfloor : (66*p)^2≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (hA : ∀i,‖A i‖≤a)
    (B : Complement n j S→Vector)
    (hB : ∀i∈collar n j S,‖complementL S B i‖≤p/Real.sqrt β) :
    |selectedScoreRemainder n j β α S A B|≤
      (148204/3:ℝ)*factorFourthBudget*a*(p^3/Real.sqrt β)*(S.card:ℝ) :=by
  have hβpos : 0<β:=by linarith
  have hb:=selected_score_cubic_radius hα0 hα8 hβ ha
    (div_nonneg hp (Real.sqrt_nonneg β)) (thermal_radius_le hβpos hp hfloor) n j S A hA B hB
  have he : (148204/3:ℝ)*β*factorFourthBudget*a*(p/Real.sqrt β)^3*(S.card:ℝ)=
      (148204/3:ℝ)*factorFourthBudget*a*(p^3/Real.sqrt β)*(S.card:ℝ):=by
    calc
      _=(148204/3:ℝ)*factorFourthBudget*a*(β*(p/Real.sqrt β)^3)*(S.card:ℝ):=by ring
      _=_:=by rw [thermal_cube_identity hβpos p]
  rwa [he] at hb

/-- Separate the raw common history coupling from a comparable thermal chart scale. -/
theorem selected_score_cubic_thermal_window {α β b a p : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b) (hβb : β≤2*b)
    (ha : 0≤a) (hp : 0≤p) (hfloor : (66*p)^2≤b)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (hA : ∀i,‖A i‖≤a)
    (B : Complement n j S→Vector)
    (hB : ∀i∈collar n j S,‖complementL S B i‖≤p/Real.sqrt b) :
    |selectedScoreRemainder n j β α S A B|≤
      (296408/3:ℝ)*factorFourthBudget*a*(p^3/Real.sqrt b)*(S.card:ℝ) :=by
  have hh:=selected_score_cubic_radius hα0 hα8 hβ ha
    (div_nonneg hp (Real.sqrt_nonneg b)) (thermal_radius_le hb hp hfloor) n j S A hA B hB
  have hm:=mul_le_mul_of_nonneg_right hβb
    (by positivity [factorFourthBudget_pos] : 0≤(148204/3:ℝ)*factorFourthBudget*a*(p/Real.sqrt b)^3*(S.card:ℝ))
  have he:=thermal_cube_identity hb p
  have hscale:=congrArg (fun x : ℝ=>(296408/3:ℝ)*factorFourthBudget*a*x*(S.card:ℝ)) he
  nlinarith only [hh,hm,hscale]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreRemainder
