/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentHessianRemainder
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse

/-!
# Global jets of normalized SU(2) Wilson kernel factors

The actual Haar normalizer satisfies
`D log Z_s(q)[d] = s E_{s,q} pairing(v,d)` and
`D2 log Z_s(q)[e,d] = s^2 Cov_{s,q}(pairing(v,d),pairing(v,e))`.
No lower bound on the length of q is used. Its first operator norm is at
most |s| and its second multilinear norm is at most 2s^2. The relative
kernel cost has first norm at most 2|s| and second norm at most 2s^2.
For s>=0 and norm(q)<=1, all its jets through order two are bounded by
4(s+1)^2, including the value.

Put R=exp(pi)+1 and G=4096R^2. On the complete principal root domain,
for 0<=alpha<=8 and beta>=1, every actual normalized history factor has
second jet norm at most 2 beta^2 G. Constants precede retained fields,
volume and every finite history depth. The ordered path products and
changing retained-link contribution are kept exactly. Zero path means
are included; no radial decomposition at a singular centre is used.

The quadratic parameter cost is necessary in the global statement:
at q=0, the relative-kernel Hessian in the real quaternion direction
is exactly s^2/4. No global O(s) second-jet budget exists. This does not
obstruct estimates on regular retained domains with paid bad sectors.
No current-law source ratio, spatial inverse bound, signed reserve or
nonlinear iteration follows from these global jet bounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical
open SU2WilsonAveragedStein WilsonBlockElimination WilsonBoundaryResponse

def pairingMark (d : ℍ) : C(SU2,ℝ):=⟨fun v=>pairing v d,by fun_prop⟩

lemma continuous_weight_line (s : ℝ) (q d : ℍ) :
    Continuous (fun z : ℝ×SU2=>weight s (q+z.1 • d) z.2):=by
  change Continuous (fun z : ℝ×SU2=>Real.exp (s*pairing z.2 (q+z.1 • d)))
  unfold pairing
  fun_prop

lemma hasDerivAt_weight_line (s : ℝ) (q d : ℍ) (t : ℝ) (v : SU2) :
    HasDerivAt (fun r : ℝ=>weight s (q+r • d) v)
      (-(-s)*(weight s (q+t • d) v*pairingMark d v)) t :=by
  have h: HasDerivAt (fun r : ℝ=>s*pairing v (q+r • d)) (s*pairing v d) t:=by
    simp only [pairing,inner_add_right,inner_smul_right]
    convert! ((hasDerivAt_id t).mul_const ⟪quaternion v,d⟫_ℝ).const_add
      ⟪quaternion v,q⟫_ℝ |>.const_mul s using 1
    ring
  convert! h.exp using 1
  simp only [weight,ContinuousMap.coe_mk,pairingMark]
  ring

lemma hasDerivAt_logZ_line (s : ℝ) (q d : ℍ) (t : ℝ) :
    HasDerivAt (fun r : ℝ=>Real.log (Z s (q+r • d)))
      (s*expectation volume (weight s (q+t • d)) (pairingMark d)) t :=by
  have h:=hasDerivAt_logPartition (volume : Measure SU2) (-s)
    (fun r=>weight s (q+r • d)) (fun _=>pairingMark d)
    (continuous_weight_line s q d)
    (by change Continuous (fun z : ℝ×SU2=>pairing z.2 d);unfold pairing;fun_prop)
    (hasDerivAt_weight_line s q d) t (weight_pos _ _)
  simpa only [logPartition,Z,neg_neg] using h

lemma logZ_fderiv (s : ℝ) (q d : ℍ) :
    fderiv ℝ (fun a : ℍ=>Real.log (Z s a)) q d=
      s*expectation volume (weight s q) (pairingMark d) :=by
  have hf:=((contDiff_Z s).log (fun a=>(Z_pos s a).ne')).differentiable (by simp)
  have hline: HasDerivAt (fun t : ℝ=>q+t • d) d 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add q
  have h:= (hf (q+0 • d)).hasFDerivAt.comp_hasDerivAt 0 hline
  simpa only [zero_smul,add_zero] using h.unique (hasDerivAt_logZ_line s q d 0)

lemma logZ_hessian (s : ℝ) (q d e : ℍ) :
    fderiv ℝ (fderiv ℝ (fun a : ℍ=>Real.log (Z s a))) q e d=
      s^2*covariance volume (weight s q) (pairingMark d) (pairingMark e) :=by
  let L:=fun a : ℍ=>Real.log (Z s a)
  have hL : ContDiff ℝ ω L:=(contDiff_Z s).log (fun a=>(Z_pos s a).ne')
  have hdiff : Differentiable ℝ (fun a : ℍ=>fderiv ℝ L a d):=
    ((hL.fderiv_right (m:=ω) (by simp)).clm_apply (contDiff_const (c:=d))).differentiable (by simp)
  have hline: HasDerivAt (fun t : ℝ=>q+t • e) e 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add q
  have h:= (hdiff (q+0 • e)).hasFDerivAt.comp_hasDerivAt 0 hline
  have heq : (fun t : ℝ=>fderiv ℝ L (q+t • e) d)=
      fun t=>s*expectation volume (weight s (q+t • e)) (pairingMark d):=by
    funext t;exact logZ_fderiv s _ d
  have hE:=hasDerivAt_expectation (volume : Measure SU2) (-s)
    (fun t=>weight s (q+t • e)) (fun _=>pairingMark e)
    (fun _=>pairingMark d) (fun _=>0)
    (continuous_weight_line s q e)
    (by change Continuous (fun z : ℝ×SU2=>pairing z.2 e);unfold pairing;fun_prop)
    (by change Continuous (fun z : ℝ×SU2=>pairing z.2 d);unfold pairing;fun_prop)
    continuous_const (hasDerivAt_weight_line s q e)
    (fun _ _=>hasDerivAt_const _ _) 0 (weight_pos _ _)
  have hE':HasDerivAt (fun t : ℝ=>s*expectation volume (weight s (q+t • e)) (pairingMark d))
      (s^2*covariance volume (weight s q) (pairingMark d) (pairingMark e)) 0:=by
    refine (hE.const_mul s).congr_deriv ?_
    simp only [zero_smul,add_zero,expectation,ContinuousMap.zero_apply,mul_zero,integral_zero,zero_div]
    ring
  change HasDerivAt (fun t : ℝ=>fderiv ℝ L (q+t • e) d) _ 0 at h
  rw [heq] at h
  have hh:=h.unique hE'
  simpa [L,fderiv_clm_apply ((hL.fderiv_right (m:=ω) (by simp)).differentiable (by simp) q)
    (differentiableAt_const (c:=d))] using hh

lemma norm_logZ_fderiv (s : ℝ) (q : ℍ) :
    ‖fderiv ℝ (fun a : ℍ=>Real.log (Z s a)) q‖≤|s| :=by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg s)
  intro d
  rw [Real.norm_eq_abs,logZ_fderiv,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_expectation_le (volume : Measure SU2) (weight s q) (pairingMark d) (weight_pos _ _)
      (fun v=>abs_pairing_le v d)) (abs_nonneg s)

lemma norm_logZ_second (s : ℝ) (q : ℍ) :
    ‖iteratedFDeriv ℝ 2 (fun a : ℍ=>Real.log (Z s a)) q‖≤2*s^2 :=by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity : 0≤2*s^2)
  intro m
  rw [Real.norm_eq_abs,iteratedFDeriv_two_apply,logZ_hessian,abs_mul,abs_of_nonneg (sq_nonneg s)]
  let d:=m 1
  let e:=m 0
  have hh:=abs_covariance_le (volume : Measure SU2) (weight s q) (pairingMark d) (pairingMark e)
    (weight_pos _ _) (norm_nonneg d) (norm_nonneg e)
    (fun v=>abs_pairing_le v d) (fun v=>abs_pairing_le v e)
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg s)).trans_eq (by
    simp only [Fin.prod_univ_two];dsimp [d,e];ring)

lemma relativeKernelCost_log (s : ℝ) (q : ℍ) (v : SU2) :
    relativeKernelCost s q v=(-s)*pairing v q+Real.log (Z s q)+Real.log (rho s 1 1) :=by
  unfold SU2WilsonAveragedClassical.relativeKernelCost
  rw [rho,Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp]
  ring

lemma relativeKernelCost_fderiv (s : ℝ) (q : ℍ) (v : SU2) :
    fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v) q=
      (-s) • innerSL ℝ (quaternion v)+fderiv ℝ (fun a : ℍ=>Real.log (Z s a)) q :=by
  have hlog:=((contDiff_Z s).log (fun a=>(Z_pos s a).ne')).differentiable (by simp)
  have h:=(((innerSL ℝ (quaternion v)).hasFDerivAt.const_mul (-s)).add
    ((hlog q).hasFDerivAt)).add_const (Real.log (rho s 1 1))
  have he : (fun a : ℍ=>(-s)*pairing v a+Real.log (Z s a)+Real.log (rho s 1 1))=
      fun a=>relativeKernelCost s a v:=funext (fun a=>(relativeKernelCost_log s a v).symm)
  exact he ▸ h.fderiv

lemma relativeKernelCost_hessian (s : ℝ) (q : ℍ) (v : SU2) :
    fderiv ℝ (fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v)) q=
      fderiv ℝ (fderiv ℝ (fun a : ℍ=>Real.log (Z s a))) q :=by
  have he : fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v)=
      fun q=>(-s) • innerSL ℝ (quaternion v)+fderiv ℝ (fun a : ℍ=>Real.log (Z s a)) q:=
    funext (fun q=>relativeKernelCost_fderiv s q v)
  rw [he]
  have hd:=(((contDiff_Z s).log (fun a=>(Z_pos s a).ne')).fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  exact ((hd q).hasFDerivAt.const_add ((-s) • innerSL ℝ (quaternion v))).fderiv

lemma relativeKernelCost_first_bound (s : ℝ) (q : ℍ) (v : SU2) :
    ‖fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v) q‖≤2*|s| :=by
  rw [relativeKernelCost_fderiv]
  have hh:=norm_add_le ((-s) • innerSL ℝ (quaternion v))
    (fderiv ℝ (fun a : ℍ=>Real.log (Z s a)) q)
  have hn : ‖innerSL ℝ (quaternion v)‖≤1:=by simp
  rw [norm_smul,Real.norm_eq_abs,abs_neg] at hh
  have hm:=mul_le_mul_of_nonneg_left hn (abs_nonneg s)
  have hb:=norm_logZ_fderiv s q
  nlinarith only [hh,hm,hb]

lemma relativeKernelCost_second_bound (s : ℝ) (q : ℍ) (v : SU2) :
    ‖iteratedFDeriv ℝ 2 (fun a : ℍ=>relativeKernelCost s a v) q‖≤2*s^2 :=by
  have he : iteratedFDeriv ℝ 2 (fun a : ℍ=>relativeKernelCost s a v) q=
      iteratedFDeriv ℝ 2 (fun a : ℍ=>Real.log (Z s a)) q:=by
    ext m
    simp only [iteratedFDeriv_two_apply,relativeKernelCost_hessian]
  rw [he]
  exact norm_logZ_second s q

lemma relativeKernelCost_zero_bound {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (v : SU2) :
    |relativeKernelCost s q v|≤4*s :=by
  have hlog (q : ℍ) (hq : ‖q‖≤1) (v : SU2) : |Real.log (rho s q v)|≤2*s:=by
    have hr:=rho_bounds hs hq v
    have hl:=Real.log_le_log (Real.exp_pos (-2*s)) hr.1
    have hu:=Real.log_le_log (rho_pos s q v) hr.2
    rw [Real.log_exp] at hl hu
    exact abs_le.mpr ⟨by linarith only [hl],hu⟩
  have hq':=hlog q hq v
  have hr:=hlog 1 (by simp) 1
  change |-Real.log (rho s q v)+Real.log (rho s 1 1)|≤_
  exact (abs_add_le _ _).trans (by rw [abs_neg];linarith only [hq',hr])

theorem kernel_jet_global {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (v : SU2)
    (k : ℕ) (hk : k≤2) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ=>relativeKernelCost s a v) q‖≤4*(s+1)^2 :=by
  interval_cases k
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact (relativeKernelCost_zero_bound hs q hq v).trans (by nlinarith only [hs,sq_nonneg s])
  · rw [norm_iteratedFDeriv_one]
    have h:=relativeKernelCost_first_bound s q v
    rw [abs_of_nonneg hs] at h
    exact h.trans (by nlinarith only [hs,sq_nonneg s])
  · exact (relativeKernelCost_second_bound s q v).trans (by nlinarith only [hs,sq_nonneg s])

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonAveragedRooted SU2WilsonAveragedPaths SU2WilsonAveragedBlock
open WilsonConditionalThird SU2WilsonJets SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedRegional SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedHaarQuadratic
open SU2WilsonAveragedSmallFieldVariance
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

def globalRootRate : ℝ:=Real.exp Real.pi+1

lemma globalRootRate_one_le : 1≤globalRootRate:=by
  unfold globalRootRate
  linarith only [Real.exp_pos Real.pi]

private lemma jet_root_exp_global (n : ℕ) (B : Tangent n) (hB : ∀i,‖B i‖≤Real.pi)
    (i : RootIndex n) : JetBoundAt (fun A : Tangent n=>quaternion (expChart (A i))) B globalRootRate :=by
  let L : Tangent n→L[ℝ] ℍ:=imaginaryL.comp (ContinuousLinearMap.proj i)
  have hL : ‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    simpa only [L,ContinuousLinearMap.comp_apply,imaginaryL_apply,norm_imaginary,
      ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm A i
  refine ⟨contDiff_quaternion_expChart.comp (contDiff_apply ℝ (fun _ => Vector) i),fun k=>?_⟩
  cases k with
  | zero=>simp [norm_iteratedFDeriv_zero]
  | succ k=>
    have hh:=norm_iteratedFDeriv_exp_comp_le L hL B (k+1)
    have he : (fun A : Tangent n=>quaternion (expChart (A i)))=
        fun A=>NormedSpace.exp (L A):=by
      funext A
      simp only [quaternion_expChart,L,ContinuousLinearMap.comp_apply,imaginaryL_apply,
        ContinuousLinearMap.proj_apply]
    rw [he]
    calc
      _≤Real.exp ‖L B‖:=hh
      _≤Real.exp Real.pi:=Real.exp_le_exp.mpr (by
        simpa only [L,ContinuousLinearMap.comp_apply,imaginaryL_apply,norm_imaginary,
          ContinuousLinearMap.proj_apply] using hB i)
      _≤globalRootRate:=by unfold globalRootRate;linarith
      _≤globalRootRate^(k+1):=le_self_pow₀ globalRootRate_one_le (by omega)

lemma jet_root_link_global (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀i,‖B i‖≤Real.pi) (e : Link 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n=>quaternion (rootedChart n V A e)) B globalRootRate :=by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  · simp only [rootedChart,rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
    refine ⟨contDiff_const,fun k=>?_⟩
    cases k with
    | zero=>simp [norm_iteratedFDeriv_zero]
    | succ k=>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,norm_zero]
      exact pow_nonneg (by linarith only [globalRootRate_one_le]) _
  · simp only [rootedChart,rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,
      quaternion_mul]
    simpa only [add_zero] using jet_mul (by linarith only [globalRootRate_one_le]) le_rfl
      (jet_root_exp_global n B hB (.inl i)) (jet_const B (V i))
  · simp only [rootedChart,rootedSection,blockIndexEquiv_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused]
    by_cases hj : IsTree j.val
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,Pi.one_apply]
      refine ⟨contDiff_const,fun k=>?_⟩
      cases k with
      | zero=>simp [norm_iteratedFDeriv_zero]
      | succ k=>
        simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,norm_zero]
        exact pow_nonneg (by linarith only [globalRootRate_one_le]) _
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj,Pi.mul_apply,quaternion_mul]
      simpa only [add_zero] using jet_mul (by linarith only [globalRootRate_one_le]) le_rfl
        (jet_root_exp_global n B hB (.inr ⟨j,hj⟩))
        (jet_const B (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V ⟨j,hj⟩))

lemma rooted_link_global (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀i,‖B i‖≤Real.pi) (e : Link 4 (doubleIndex n)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n=>quaternion (rootedChart n V A e)) B‖≤globalRootRate^k:=
  (jet_root_link_global n V B hB e).2 k

lemma rooted_mean_global (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀i,‖B i‖≤Real.pi) (l : Link 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n=>mean (rootedChart n V A) l) B‖≤(2*globalRootRate)^k :=by
  let f (ε : MaxwellAveragedBlock.Cell 4) (A : Tangent n):=
    quaternion (path (rootedChart n V A) l ε)
  have hj (ε : MaxwellAveragedBlock.Cell 4) : JetBoundAt (f ε) B (2*globalRootRate):=by
    dsimp only [f]
    simp only [path_eq_gaugeFix_pair,gaugeFix_rootedChart,quaternion_mul]
    simpa only [two_mul] using jet_mul (by linarith only [globalRootRate_one_le])
      (by linarith only [globalRootRate_one_le])
      (jet_root_link_global n V B hB (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))
      (jet_root_link_global n V B hB (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))
  have hsum : ContDiff ℝ ω (fun A=>∑ε : MaxwellAveragedBlock.Cell 4,f ε A):=
    ContDiff.sum (fun ε _=>(hj ε).1)
  change ‖iteratedFDeriv ℝ k (fun A : Tangent n=>(1/16:ℝ) • ∑ε : MaxwellAveragedBlock.Cell 4,f ε A) B‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hsum.of_le (by simp)).contDiffAt,norm_smul]
  rw [iteratedFDeriv_fun_sum_apply (fun ε _=>((hj ε).1.of_le (by simp)).contDiffAt)]
  calc
    _≤|(1/16:ℝ)| * ∑ε : MaxwellAveragedBlock.Cell 4,‖iteratedFDeriv ℝ k (f ε) B‖:=by
      simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg (1/16:ℝ))
    _≤|(1/16:ℝ)| * ∑_ε : MaxwellAveragedBlock.Cell 4,(2*globalRootRate)^k:=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun ε _=>(hj ε).2 k)) (abs_nonneg _)
    _=_:=by norm_num [MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin];ring

lemma finePlaquette_second_global (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀i,‖B i‖≤Real.pi) (p : Plaquette 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 2 (fun A : Tangent n=>finePlaquetteMark n 0 V p A) B‖≤(4*globalRootRate)^2 :=by
  let q:=fun A : Tangent n=>quaternion (holonomy (fun i=>rootedChart n V A (linkAt p i)))
  have hR : 0≤globalRootRate:=by linarith only [globalRootRate_one_le]
  have hq : JetBoundAt q B (4*globalRootRate):=by
    have h0:=jet_root_link_global n V B hB (linkAt p 0)
    have h1:=jet_root_link_global n V B hB (linkAt p 1)
    have h2:=jet_star (jet_root_link_global n V B hB (linkAt p 2))
    have h3:=jet_star (jet_root_link_global n V B hB (linkAt p 3))
    have hh:=jet_mul (by positivity) hR (jet_mul (by positivity) hR (jet_mul hR hR h0 h1) h2) h3
    simpa only [q,holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
      show globalRootRate+globalRootRate+globalRootRate+globalRootRate=4*globalRootRate by ring] using hh
  have he : (fun A : Tangent n=>finePlaquetteMark n 0 V p A)=
      fun A=>1-realCLM (q A):=by
    funext A
    change SU2WilsonBlockIntegration.potential (holonomy (fun i=>rootedChart n V A (linkAt p i)))=_
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply]
  rw [he]
  change ‖iteratedFDeriv ℝ 2 ((fun _ : Tangent n=>(1:ℝ))-(realCLM ∘ q)) B‖≤_
  rw [iteratedFDeriv_sub_apply contDiffAt_const ((realCLM.contDiff.comp hq.1).of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_of_ne (by decide : (2:ℕ)≠0),Pi.zero_apply,zero_sub,norm_neg]
  have hh:=realCLM.norm_iteratedFDeriv_comp_left (x:=B) hq.1.contDiffAt (by simp : (2:ℕ∞ω)≤ω)
  exact hh.trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans
    ((one_mul _).le.trans (hq.2 2)))

lemma rooted_kernel_second_global {s : ℝ} (hs : 0≤s) (n : ℕ) (V : Field n)
    (B : Tangent n) (hB : ∀i,‖B i‖≤Real.pi) (l : Link 4 n) :
    ‖iteratedFDeriv ℝ 2 (fun A : Tangent n=>relativeKernelCost s (mean (rootedChart n V A) l) (V l)) B‖≤
      32*globalRootRate^2*(s+1)^2 :=by
  have hh:=norm_iteratedFDeriv_comp_le (analytic_relativeKernelCost s (V l))
    (contDiff_mean_rootedChart n V l) (by simp : (2:ℕ∞ω)≤ω) B
    (fun i hi=>kernel_jet_global hs _ (norm_mean_le _ l) (V l) i hi)
    (fun i _ _=>rooted_mean_global n V B hB l i)
  change ‖iteratedFDeriv ℝ 2 (fun A : Tangent n=>relativeKernelCost s (mean (rootedChart n V A) l) (V l)) B‖≤_ at hh
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul] at hh
  exact hh.trans_eq (by ring)

def globalFactorBudget : ℝ:=4096*globalRootRate^2

lemma globalFactorBudget_pos : 0<globalFactorBudget:=by
  unfold globalFactorBudget
  positivity [show 0<globalRootRate by linarith only [globalRootRate_one_le]]

open WilsonConditionalCenter (logFactor)
open SU2WilsonAveragedRegional SU2WilsonAveragedHaarHistory SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedFixedRoot

lemma logFactor_second_global (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤Real.pi) (f : FactorIndex n 0) :
    ‖iteratedFDeriv ℝ 2 (logFactor n β α V f) B‖≤β^2*globalFactorBudget :=by
  have hβ0 : 0≤β:=by linarith
  have hR : 0≤globalRootRate^2:=sq_nonneg _
  cases f with
  | inl p=>
    have he : logFactor n β α V (.inl p)=β • (logFactor n 1 α V (.inl p)):=by
      funext Y;simp only [logFactor,factorValue,Pi.smul_apply,smul_eq_mul,one_mul]
    have hunit : logFactor n 1 α V (.inl p)=fun Y : Tangent n=>finePlaquetteMark n 0 V p Y:=by
      funext Y
      change (1:ℝ)*groupFinePlaquetteMark n 0 V p (fun i=>expChart (Y i))=_
      rw [one_mul,groupFinePlaquetteMark_expChart]
    rw [he,iteratedFDeriv_const_smul_apply ((analytic_logFactor n 1 α V (.inl p)).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ0,hunit]
    have hh:=mul_le_mul_of_nonneg_left (finePlaquette_second_global n V B hB p) hβ0
    apply hh.trans
    unfold globalFactorBudget
    have hp:=mul_nonneg (by nlinarith only [hβ] : 0≤β^2-β) hR
    nlinarith only [hp,mul_nonneg hβ0 hR]
  | inr l=>
    have hh:=rooted_kernel_second_global (mul_nonneg hα0 hβ0) n V B hB l
    change ‖iteratedFDeriv ℝ 2 (logFactor n β α V (.inr l)) B‖≤_ at hh
    apply hh.trans
    have hs : 0≤α*β+1:=by positivity
    have hs9 : α*β+1≤9*β:=by nlinarith only [hβ,mul_le_mul_of_nonneg_right hα8 hβ0]
    have hp:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs9 2)
      (mul_nonneg (by norm_num : (0:ℝ)≤32) hR)
    unfold globalFactorBudget
    nlinarith only [hp,mul_nonneg (sq_nonneg β) hR]

open WilsonBoundaryScoreForcing WilsonCurrentScoreForcing WilsonCurrentScoreRemainder

lemma new_kernel_second_global (n : ℕ) {α β : ℝ} (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β)
    (V : Field n) (X : HistoryTangent n 1) (hX : ∀i,‖X i‖≤Real.pi)
    (l : Link 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 2 (fun B : HistoryTangent n 1=>
      kernelFactor n (α*β) 1 V (.inr l) (fun i=>expChart (B i))) X‖≤2*β^2*globalFactorBudget :=by
  let R:=referenceLift V
  let M : HistoryTangent n 1→ℍ:=
    (fun B : Tangent (doubleIndex n)=>mean (rootedChart (doubleIndex n) R B) l)∘topL n 1
  let v : HistoryTangent n 1→ℍ:=
    (fun B : Tangent n=>quaternion (rootedChart n V B l))∘olderL n 0
  let w : HistoryTangent n 1→ℍ:=fun _=>quaternion (R l)
  have htop (i : RootIndex (doubleIndex n)) : ‖topL n 1 X i‖≤Real.pi:=hX (.inr i)
  have hold (i : RootIndex n) : ‖olderL n 0 X i‖≤Real.pi:=hX (.inl i)
  have hM : JetBoundAt M X (2*globalRootRate):=jet_comp_linear _ X (topL n 1) (norm_topL_le n 1)
    ⟨contDiff_mean_rootedChart _ R l,fun k=>rooted_mean_global _ R _ htop l k⟩
  have hv : JetBoundAt v X globalRootRate:=jet_comp_linear _ X (olderL n 0) (norm_olderL_le n 0)
    ⟨contDiff_quaternion_rootedChart n V l,fun k=>rooted_link_global n V _ hold l k⟩
  have hw : JetBoundAt w X 0:=jet_const X (R l)
  have hb:=logFactor_second_global (doubleIndex n) hα0 hα8 hβ R (topL n 1 X) htop (.inr l)
  have hbase:=norm_jet_comp_linear_le (logFactor (doubleIndex n) β α R (.inr l))
    (analytic_logFactor _ _ _ _ _) (topL n 1) (norm_topL_le n 1) X 2
  have hR0 : 0≤globalRootRate:=by linarith only [globalRootRate_one_le]
  have hpair:=norm_inner_jet_le (a:=globalRootRate) (b:=2*globalRootRate) (C:=1) (D:=1)
    hv.1 hM.1 hR0 (by positivity) zero_le_one zero_le_one X
    (fun k=>by simpa only [mul_one] using hv.2 k) (fun k=>by simpa only [mul_one] using hM.2 k) 2
  have hconst:=norm_inner_jet_le (a:=0) (b:=2*globalRootRate) (C:=1) (D:=1)
    hw.1 hM.1 le_rfl (by positivity) zero_le_one zero_le_one X
    (fun k=>by simpa only [mul_one] using hw.2 k) (fun k=>by simpa only [mul_one] using hM.2 k) 2
  let f : HistoryTangent n 1→ℝ:=(logFactor (doubleIndex n) β α R (.inr l))∘topL n 1
  let d : HistoryTangent n 1→ℝ:=fun B=>⟪v B,M B⟫_ℝ-⟪w B,M B⟫_ℝ
  have hd : ContDiff ℝ ω d:=(hv.1.inner ℝ hM.1).sub (hw.1.inner ℝ hM.1)
  have hfn : ContDiff ℝ ω f:=(analytic_logFactor _ _ _ _ _).comp (topL n 1).contDiff
  have he : (fun B : HistoryTangent n 1=>kernelFactor n (α*β) 1 V (.inr l) (fun i=>expChart (B i)))=
      f-(α*β) • d:=by
    funext B
    exact relativeKernelCost_change_retained (α*β) (M B) (rootedChart n V (olderL n 0 B) l) (R l)
  rw [he,iteratedFDeriv_sub_apply (i:=2) (f:=f) (g:=(α*β) • d)
    (hfn.of_le (by simp)).contDiffAt
    (((contDiff_const : ContDiff ℝ ω (fun _ : HistoryTangent n 1=>(α*β))).smul hd).of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_smul_apply (hd.of_le (by simp)).contDiffAt]
  have hD : ‖iteratedFDeriv ℝ 2 d X‖≤13*globalRootRate^2:=by
    change ‖iteratedFDeriv ℝ 2 ((fun B=>⟪v B,M B⟫_ℝ)-(fun B=>⟪w B,M B⟫_ℝ)) X‖≤_
    rw [iteratedFDeriv_sub_apply (i:=2) ((hv.1.inner ℝ hM.1).of_le (by simp)).contDiffAt
      ((hw.1.inner ℝ hM.1).of_le (by simp)).contDiffAt]
    have ht:=norm_sub_le (iteratedFDeriv ℝ 2 (fun B=>⟪v B,M B⟫_ℝ) X)
      (iteratedFDeriv ℝ 2 (fun B=>⟪w B,M B⟫_ℝ) X)
    nlinarith only [ht,hpair,hconst]
  have hn:=norm_sub_le (iteratedFDeriv ℝ 2 f X) ((α*β) • iteratedFDeriv ℝ 2 d X)
  have hβ0 : 0≤β:=by linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα0 hβ0)] at hn
  have hs:=mul_le_mul_of_nonneg_right hα8 hβ0
  have hp:=mul_le_mul_of_nonneg_left hD (mul_nonneg hα0 hβ0)
  have hb0 : ‖iteratedFDeriv ℝ 2 f X‖≤β^2*globalFactorBudget:=hbase.trans hb
  have hbig : α*β*(13*globalRootRate^2)≤β^2*globalFactorBudget:=by
    unfold globalFactorBudget
    have hh:=mul_le_mul_of_nonneg_right hs (by positivity : 0≤13*globalRootRate^2)
    have hb2:=mul_nonneg (by nlinarith only [hβ] : 0≤β^2-β) (sq_nonneg globalRootRate)
    nlinarith only [hh,hb2,mul_nonneg hβ0 (sq_nonneg globalRootRate)]
  nlinarith only [hn,hb0,hp,hbig]

lemma chartFactor_second_global (n : ℕ) {α β : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) :
    ∀j (V : Field n) (X : HistoryTangent n j) (_hX : ∀i,‖X i‖≤Real.pi) (f : FactorIndex n j),
    ‖iteratedFDeriv ℝ 2 (chartFactor n j β α V f) X‖≤2*β^2*globalFactorBudget :=by
  intro j
  induction j with
  | zero=>
    intro V X hX f
    exact (logFactor_second_global n hα0 hα8 hβ V X hX f).trans (by
      nlinarith only [mul_nonneg (sq_nonneg β) globalFactorBudget_pos.le])
  | succ j ih=>
    intro V X hX f
    cases f with
    | inl p=>
      rw [fine_factor_top]
      have hc:=norm_jet_comp_linear_le (logFactor (scaleIndex n (j+1)) β α (referenceFamily n V (j+1)) (.inl p))
        (analytic_logFactor _ _ _ _ _) (topL n (j+1)) (norm_topL_le n (j+1)) X 2
      have hx : ∀i,‖topL n (j+1) X i‖≤Real.pi:=fun i=>hX (.inr i)
      have hb:=logFactor_second_global _ hα0 hα8 hβ (referenceFamily n V (j+1)) (topL n (j+1) X) hx (.inl p)
      exact (hc.trans hb).trans (by nlinarith only [mul_nonneg (sq_nonneg β) globalFactorBudget_pos.le])
    | inr k=>cases k with
      | inl k=>
        rw [older_kernel_factor]
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor n j β α V (.inr k))
          (olderL n j) (norm_olderL_le n j) X 2).trans
          (ih V (olderL n j X) (fun i=>hX (.inl i)) (.inr k))
      | inr l=>
        rw [new_kernel_pair]
        have hp : ∀i,‖lastPairL n j X i‖≤Real.pi:=by
          intro i
          exact (norm_le_pi_norm (lastPairL n j X) i).trans
            ((contraction_of_norm_le_one (lastPairL n j) (norm_lastPairL_le n j) X).trans
              ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr hX))
        exact (norm_jet_comp_linear_le _ (analytic_chartFactor_one _ β α _ (.inr (.inr l)))
          (lastPairL n j) (norm_lastPairL_le n j) X 2).trans
          (new_kernel_second_global _ hα0 hα8 hβ _ _ hp l)

lemma logZ_hessian_zero (s : ℝ) :
    fderiv ℝ (fderiv ℝ (fun q : ℍ=>Real.log (Z s q))) 0 1 1=s^2/4 :=by
  have hw : weight s 0=1:=by
    ext v;simp [weight,pairing]
  have hp (v : SU2) : pairingMark (1:ℍ) v=SU2WilsonBlockIntegration.Thermal.scalar v:=by
    simp only [pairingMark,ContinuousMap.coe_mk,pairing_eq_re,star_one,mul_one,
      scalar_eq_quaternion_re]
  have hz : (∫v : SU2,SU2WilsonBlockIntegration.Thermal.scalar v)=0:=by
    simp only [SU2WilsonBlockIntegration.Thermal.scalar,integral_neg,
      SU2WilsonBlockIntegration.integral_traceScore_zero,neg_zero]
  rw [logZ_hessian,hw]
  simp only [covariance,expectation,ContinuousMap.one_apply,one_mul,ContinuousMap.mul_apply]
  simp_rw [hp,←pow_two]
  rw [hz,SU2WilsonAveragedNormalizerHessian.scalar_second_moment]
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,div_one]
  ring

theorem kernel_hessian_zero (s : ℝ) (v : SU2) :
    fderiv ℝ (fderiv ℝ (fun q : ℍ=>relativeKernelCost s q v)) 0 1 1=s^2/4 :=by
  rw [relativeKernelCost_hessian,logZ_hessian_zero]

theorem no_global_linear_second_budget :
    ¬∃C : ℝ,∀s : ℝ,1≤s→∀q : ℍ,‖q‖≤1→∀v : SU2,
      ‖iteratedFDeriv ℝ 2 (fun a : ℍ=>relativeKernelCost s a v) q‖≤C*s :=by
  rintro ⟨C,hC⟩
  let s : ℝ:=4*(|C|+1)
  have hs : 1≤s:=by dsimp [s];linarith only [abs_nonneg C]
  have h:=hC s hs 0 (by simp) 1
  have hl:=(iteratedFDeriv ℝ 2 (fun a : ℍ=>relativeKernelCost s a (1:SU2)) 0).le_opNorm ![1,1]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,kernel_hessian_zero,
    Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg s),
    Fin.prod_univ_two,norm_one,mul_one] at hl
  norm_num only [show |(4:ℝ)|=4 by norm_num] at hl
  have hs0 : 0<s:=lt_of_lt_of_le (by norm_num) hs
  have hl':s^2/4≤C*s:=hl.trans h
  have hb:=mul_le_mul_of_nonneg_right (le_abs_self C) hs0.le
  dsimp [s] at hl' hb
  nlinarith only [hl',hb,abs_nonneg C,sq_nonneg (|C|+1)]

end Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets
