/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCurvedComparison
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalBudget
/-!
# Full-Haar peak entropy for actual generated Wilson conditionals

Reflect a unit quaternion v through w by w*v^(-1)*w. The exact normalized
output kernel satisfies a multiplicative reflection estimate. Cauchy--Schwarz
preserves it under arbitrary positive incoming mixtures, without a derivative
or norm assumption on that incoming density. Thus at a regional maximum w
of the actual generated prior P,

  P(u) >= P(w)*exp(-2*s*sum_i potential(u_i*w_i^(-1))).

Its full-Haar regional partition is at least P(w)*laplace(2*s)^card(S).
The rooted coordinates retain their original right frames. Exterior fields,
retained fields and every finite positive history are arbitrary.

For the actual next normalized kernel, the curved ordered-path comparison
and cancellation of the genuine first responses give a reflected product
bound. Alignment within 1/16 is required only at the maximum, for kernel
factors touching the selected roots. Untouched factors cancel exactly;
remote fields are unrestricted. The integration variables range over the
entire product group, including fields with zero path means.

The actual joint weight has the same peak lower envelope at
B(s)=2^94*(s+1). At s=4*betaStart, beta>=1 and betaStart/2<=beta, this is at
most 2^98*beta. Hence a global quadratic upper cap for the actual sourced
weight at rate kappa*beta, 0<kappa<=1, gives

  log(Z_t)-log(Z_0)-(log(P_t(z))-log(P_0(w)))
    <= 8*log(2^98/kappa)*card(S).

Both moving group-cost minima and both exact Haar normalizers remain.
The complete integer-path source and every constant-width Wilson prefix
are instantiated. Entropy counts the declared selected roots; enlarging
that set to a collar also enlarges this count.

The alignment of an actual generated maximum and the sourced global
quadratic cap are explicit analytic premises, not conclusions. No Haar-chart
minimum is substituted for a group-cost minimum. The collar's actual law,
comparison of the minimum shift to retained data, connected bad-field
interfaces, generated-form preservation and the signed contact-minus-variance
reserve remain separate obligations. This does not assert the unconditioned
current source bound or a nonlinear iteration theorem.
An annular extension needs only `3/4 <= norm(mean W l)` for factors
meeting the selected roots at the supplied actual joint maximum. No
alignment with the retained link is required. The same width-linear
`jointPeakScale` and full-Haar denominator bound hold. Its proof patches
local normalizer Taylor control to the global Lipschitz estimate, so the
fluctuating field may have zero means. Earlier aligned APIs are compatibility
wrappers. Establishing an annulus at arbitrary actual maxima, source upper
integrals, moving minima, coupled collar/reference payment and the positive
signed reserve remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Finset
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedPeak
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel WilsonGeneratedFisher
open WilsonBlockElimination SU2WilsonBlockIntegration

def reflect (w v : SU2) : SU2:=w*v⁻¹*w

lemma quaternion_add_reflect (w v : SU2) :
    quaternion v+quaternion (reflect w v)=
      (2*(quaternion (v*w⁻¹)).re) • quaternion w := by
  let q:=quaternion (v*w⁻¹)
  have hv : quaternion v=q*quaternion w:=by
    dsimp only [q]
    rw [←quaternion_mul]
    congr 1
    group
  have hr : quaternion (reflect w v)=star q*quaternion w:=by
    rw [←SU2WilsonAveragedLinearization.quaternion_inv_star,←quaternion_mul]
    congr 1
    dsimp only [reflect]
    group
  rw [hv,hr,←add_mul,Quaternion.self_add_star']
  exact Quaternion.coe_mul_eq_smul _ _

lemma pairing_reflect (w v : SU2) (q : ℍ) :
    pairing v q+pairing (reflect w v) q=
      (2*(1-potential (v*w⁻¹)))*pairing w q := by
  rw [pairing,pairing,←inner_add_left,quaternion_add_reflect,inner_smul_left]
  simp only [starRingEnd_apply,star_trivial,Thermal.potential_eq,scalar_eq_quaternion_re,pairing]
  ring

lemma rho_reflection {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (w v : SU2) :
    rho s q w^2≤Real.exp (2*s*potential (v*w⁻¹))*rho s q v*rho s q (reflect w v) := by
  have hp : 0≤potential (v*w⁻¹):=(potential_bounds _).1
  have hw : pairing w q≤1:=(le_abs_self _).trans ((abs_pairing_le w q).trans hq)
  have he:=pairing_reflect w v q
  have hb:=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hs) hp) (sub_nonneg.mpr hw)
  have hx : Real.exp (s*pairing w q)^2≤Real.exp (2*s*potential (v*w⁻¹))*
      (Real.exp (s*pairing v q)*Real.exp (s*pairing (reflect w v) q)):=by
    rw [pow_two,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [congrArg (fun z : ℝ=>s*z) he,hb]
  have hz:=div_le_div_of_nonneg_right hx (sq_nonneg (Z s q))
  simp only [rho,weight,ContinuousMap.coe_mk,div_pow]
  convert hz using 1 <;> first | rfl | ring_nf

lemma lower_of_reflection {a b c t : ℝ} (ha : 0<a) (hb : 0≤b) (hc : c≤a)
    (hh : a^2≤Real.exp (2*t)*b*c) : a*Real.exp (-2*t)≤b := by
  have hu:=mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.exp_pos (2*t)).le hb)
  have hsqr : a*a≤(Real.exp (2*t)*b)*a:=(by simpa only [pow_two] using hh :
    a*a≤Real.exp (2*t)*b*c).trans hu
  have hl : a≤Real.exp (2*t)*b:=(mul_le_mul_iff_left₀ ha).mp hsqr
  have hz:=mul_le_mul_of_nonneg_left hl (Real.exp_pos (-2*t)).le
  have he : Real.exp (-2*t)*Real.exp (2*t)=1:=by
    rw [←Real.exp_add,show -2*t+2*t=0 by ring,Real.exp_zero]
  rw [mul_comm a]
  simpa only [←mul_assoc,he,one_mul] using hz

section Finite
variable {ι : Type} [Fintype ι]

def distanceCost (v w : ι→SU2) : ℝ:=∑i,potential (v i*(w i)⁻¹)
lemma distanceCost_nonneg (v w : ι→SU2) : 0≤distanceCost v w:=
  sum_nonneg (fun (i : ι) _=>(potential_bounds (v i*(w i)⁻¹)).1)

lemma product_reflection {s : ℝ} (hs : 0≤s) (q : ι→ℍ) (hq : ∀i,‖q i‖≤1) (w v : ι→SU2) :
    productDensity s q w^2≤Real.exp (2*s*distanceCost v w)*
      productDensity s q v*productDensity s q (fun i=>reflect (w i) (v i)) := by
  have h:=prod_le_prod₀ (fun i (_ : i∈(univ : Finset ι))=>sq_nonneg (rho s (q i) (w i)))
    (fun (i : ι) _=>rho_reflection hs (q i) (hq i) (w i) (v i))
  simpa only [productDensity,distanceCost,mul_sum,Real.exp_sum,prod_mul_distrib,prod_pow] using h

lemma integral_exp_distanceCost {ι : Type} [Fintype ι] (t : ℝ) (w : ι→SU2) :
    (∫v : ι→SU2,Real.exp (-t*distanceCost v w))=Thermal.laplace t^Fintype.card ι := by
  have he:=WilsonRegionalMinimum.integral_root_translate w (fun v=>Real.exp (-t*distanceCost v w))
  have hu : (fun u : ι→SU2=>Real.exp (-t*distanceCost (fun i=>u i*w i) w))=
      fun u=>Real.exp (-t*SU2HaarLaplace.coordinatePotential u):=by
    funext u
    simp only [distanceCost,SU2HaarLaplace.coordinatePotential,mul_inv_cancel_right]
  rw [hu,SU2WilsonAveragedRegional.integral_exp_coordinatePotential] at he
  exact he.symm

private lemma continuous_scaled_distanceCost {ι : Type} [Fintype ι] (a b : ℝ) (w : ι→SU2) :
    Continuous (fun u : ι→SU2 => b * Real.exp (-a * distanceCost u w)) := by
  have hd : Continuous (fun u : ι→SU2 => distanceCost u w) := by
    unfold distanceCost
    apply continuous_finsetSum
    intro i _
    have hp : Continuous (fun u : ι→SU2 => u i * (w i)⁻¹) := (continuous_apply i).mul continuous_const
    exact potential.continuous.comp hp
  exact ((hd.const_mul (-a)).rexp).const_mul b

lemma haar_peak_partition_lower {ι : Type} [Fintype ι] (t : ℝ)
    (F : C(ι→SU2,ℝ)) (w : ι→SU2)
    (h : ∀v,F w*Real.exp (-t*distanceCost v w)≤F v) :
    F w*Thermal.laplace t^Fintype.card ι≤∫v : ι→SU2,F v := by
  have hh:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (continuous_scaled_distanceCost t (F w) w))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume F.continuous) h
  rwa [integral_const_mul,integral_exp_distanceCost] at hh

section Mixture
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [Nonempty X] [SecondCountableTopology X] in
private lemma ci {f : X→ℝ} (hf : Continuous f) : Integrable f μ :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

omit [Nonempty X] [SecondCountableTopology X] in
private lemma integral_sqrt_mul (f g : C(X,ℝ)) (hf : ∀x,0≤f x) (hg : ∀x,0≤g x) :
    (∫x,Real.sqrt (f x)*Real.sqrt (g x) ∂μ)≤
      Real.sqrt (∫x,f x ∂μ)*Real.sqrt (∫x,g x ∂μ) := by
  have : Fact (1≤ENNReal.ofReal (2:ℝ)):=⟨by norm_num⟩
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  let a : C(X,ℝ):=⟨fun x=>Real.sqrt (f x),by fun_prop⟩
  let b : C(X,ℝ):=⟨fun x=>Real.sqrt (g x),by fun_prop⟩
  have h:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) (p:=2) (q:=2)
    (by norm_num [Real.holderConjugate_iff])
    (ae_of_all μ (fun x=>Real.sqrt_nonneg (f x)))
    (ae_of_all μ (fun x=>Real.sqrt_nonneg (g x)))
    (show MemLp a (ENNReal.ofReal 2) μ from ContinuousMap.memLp (μ:=μ) ℝ a)
    (show MemLp b (ENNReal.ofReal 2) μ from ContinuousMap.memLp (μ:=μ) ℝ b)
  simpa only [a,b,ContinuousMap.coe_mk,Real.rpow_two,Real.sq_sqrt (hf _),
    Real.sq_sqrt (hg _)] using h

omit [Nonempty X] [SecondCountableTopology X] in
lemma mixture_reflection {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (A : C(X,ℝ)) (hA : ∀x,0<A x) (w v : ι→SU2) :
    (generatedWeight μ s Q A w)^2≤Real.exp (2*s*distanceCost v w)*
      generatedWeight μ s Q A v*generatedWeight μ s Q A (fun i=>reflect (w i) (v i)) := by
  let F : (ι→SU2)→C(X,ℝ):=fun z=>(jointDensity s Q A).curry z
  have hp (z : ι→SU2) (x : X) : 0<F z x:=jointDensity_pos s Q A hA (z,x)
  let v' : ι→SU2:=fun i=>reflect (w i) (v i)
  let C:=Real.exp (s*distanceCost v w)
  have hC : 0<C:=Real.exp_pos _
  have hx (x : X) : F w x≤C*(Real.sqrt (F v x)*Real.sqrt (F v' x)):=by
    have hh:=mul_le_mul_of_nonneg_left (product_reflection hs (Q x) (hQ x) w v) (sq_nonneg (A x))
    have he : Real.exp (2*s*distanceCost v w)=C^2:=by
      dsimp only [C]
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    rw [he] at hh
    have hsqr : (F w x)^2≤(C*(Real.sqrt (F v x)*Real.sqrt (F v' x)))^2:=by
      rw [mul_pow,mul_pow,Real.sq_sqrt (hp v x).le,Real.sq_sqrt (hp v' x).le]
      change (A x*productDensity s (Q x) w)^2≤_
      change (A x*productDensity s (Q x) w)^2≤C^2*((A x*productDensity s (Q x) v)*
        (A x*productDensity s (Q x) v'))
      dsimp only [v']
      convert hh using 1 <;> first | rfl | ring_nf
    exact (sq_le_sq₀ (hp w x).le (by positivity)).mp hsqr
  have hi:=integral_mono (ci μ (F w).continuous) (ci μ (by fun_prop)) hx
  rw [integral_const_mul] at hi
  have hh:=hi.trans (mul_le_mul_of_nonneg_left (integral_sqrt_mul μ (F v) (F v')
    (fun x=>(hp v x).le) (fun x=>(hp v' x).le)) hC.le)
  have hsqr:=mul_self_le_mul_self (integral_nonneg (fun x=>(hp w x).le)) hh
  have h0 (z : ι→SU2) : 0≤∫x,F z x ∂μ:=integral_nonneg (fun x=>(hp z x).le)
  have he : Real.exp (2*s*distanceCost v w)=C^2:=by dsimp only [C];rw [pow_two,←Real.exp_add];congr 1;ring
  rw [he]
  change (∫x,F w x ∂μ)^2≤C^2*(∫x,F v x ∂μ)*(∫x,F v' x ∂μ)
  simpa only [←pow_two,mul_pow,Real.sq_sqrt (h0 v),Real.sq_sqrt (h0 v'),mul_assoc] using hsqr
omit [Nonempty X] in
lemma generated_peak_lower {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (A : C(X,ℝ)) (hA : ∀x,0<A x) (w v : ι→SU2)
    (hmax : generatedWeight μ s Q A (fun i=>reflect (w i) (v i))≤generatedWeight μ s Q A w) :
    generatedWeight μ s Q A w*Real.exp (-2*s*distanceCost v w)≤generatedWeight μ s Q A v := by
  have hp (z : ι→SU2) : 0<generatedWeight μ s Q A z:=
    WilsonKernelTransport.generated_pos μ volume (outputKernel s Q) A hA z
  simpa only [mul_assoc] using (lower_of_reflection (hp w) (hp v).le hmax (by
    simpa only [mul_assoc] using mixture_reflection μ hs Q hQ A hA w v))

omit [Nonempty X] in
lemma generated_peak_partition_lower {s : ℝ} (hs : 0≤s)
    (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (w : ι→SU2) (hmax : ∀v,generatedWeight μ s Q A v≤generatedWeight μ s Q A w) :
    generatedWeight μ s Q A w*Thermal.laplace (2*s)^Fintype.card ι≤
      ∫v : ι→SU2,generatedWeight μ s Q A v := by
  exact haar_peak_partition_lower (2*s) (generatedWeight μ s Q A) w
    (fun v=>by simpa only [neg_mul] using generated_peak_lower μ hs Q hQ A hA w v (hmax _))

end Mixture
end Finite

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonAveragedRooted SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHaarFrames

lemma rooted_reflection (n : ℕ) (V : Field n) (u w : RootConfig n) :
    rootedSection n V (fun i=>reflect (w i) (u i))=
      fun e=>reflect (rootedSection n V w e) (rootedSection n V u e) := by
  have hr (a b r : SU2) : reflect (a*r) (b*r)=reflect a b*r:=by unfold reflect;group
  have hh (a : SU2) : reflect a a=a:=by unfold reflect;group
  funext e
  simp only [rootedSection_eq_extendNoise,Pi.mul_apply,hr]
  obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases x with (k|k)|k
  all_goals simp only [extendNoise_index]
  all_goals first | rfl | (simp only [hh]) | (split_ifs <;> simp only [hh])

lemma rooted_distanceCost (n : ℕ) (V : Field n) (u w : RootConfig n) :
    distanceCost (rootedSection n V u) (rootedSection n V w)=distanceCost u w := by
  have he (e : Link 4 (doubleIndex n)) :
      potential (rootedSection n V u e*(rootedSection n V w e)⁻¹)=
        rootedAmplitude n (fun i=>potential (u i*(w i)⁻¹)) e:=by
    rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise]
    simp only [Pi.mul_apply,mul_inv_rev,←mul_assoc,mul_inv_cancel_right]
    obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
    rcases x with (k|k)|k
    all_goals simp only [extendNoise_index,rootedAmplitude,Equiv.symm_apply_apply]
    all_goals first | rfl | (split_ifs <;> simp [Thermal.potential_eq]) | simp [Thermal.potential_eq]
  unfold distanceCost
  simp_rw [he]
  exact WilsonConditionalCenter.rootedAmplitude_sum n _

lemma distanceCost_update {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (ξ : ι→SU2) (u w : S→SU2) :
    distanceCost (Function.updateFinset ξ S u) (Function.updateFinset ξ S w)=distanceCost u w := by
  let f : ι→ℝ:=fun i=>potential (Function.updateFinset ξ S u i*(Function.updateFinset ξ S w i)⁻¹)
  change (∑i,f i)=_
  calc
    _=∑i∈S,f i:= (sum_subset (subset_univ S) (fun i _ hi=>by
      simp only [f,Function.updateFinset,dite_eq_right hi,mul_inv_cancel,Thermal.potential_eq]
      norm_num [Thermal.scalar])).symm
    _=∑i : S,f i:= (sum_coe_sort S f).symm
    _=distanceCost u w:=by simp only [f,Function.updateFinset,dite_eq_left,Subtype.property,distanceCost]

lemma reflect_update {ι : Type} [DecidableEq ι] (S : Finset ι)
    (ξ : ι→SU2) (u w : S→SU2) :
    (fun i=>reflect (Function.updateFinset ξ S w i) (Function.updateFinset ξ S u i))=
      Function.updateFinset ξ S (fun i=>reflect (w i) (u i)) := by
  funext i
  by_cases hi : i∈S
  · simp only [Function.updateFinset,dite_eq_left hi]
  · simp only [Function.updateFinset,dite_eq_right hi,reflect,mul_inv_cancel,one_mul]

def regionalPrior (n : ℕ) (s : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : C(S→SU2,ℝ):=
  ⟨fun u=>coarseDensity (doubleIndex n) s A (rootedSection n V (Function.updateFinset ξ S u)),by
    exact (coarseDensity (doubleIndex n) s A).continuous.comp
      ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset ξ S))⟩

lemma regionalPrior_pos (n : ℕ) (s : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→SU2) :
    0<regionalPrior n s A V S ξ u:=coarseDensity_pos _ _ A hA _

lemma regionalPrior_reflection (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u w : S→SU2) :
    (regionalPrior n s A V S ξ w)^2≤Real.exp (2*s*distanceCost u w)*
      regionalPrior n s A V S ξ u*regionalPrior n s A V S ξ (fun i=>reflect (w i) (u i)) := by
  have hh:=mixture_reflection volume hs (actualCenters (doubleIndex n))
    (fun U l=>norm_mean_le U l) A hA
    (rootedSection n V (Function.updateFinset ξ S w)) (rootedSection n V (Function.updateFinset ξ S u))
  simp_rw [actual_generatedWeight,rooted_distanceCost] at hh
  have he : (fun e=>reflect (rootedSection n V (Function.updateFinset ξ S w) e)
      (rootedSection n V (Function.updateFinset ξ S u) e))=
      rootedSection n V (Function.updateFinset ξ S (fun i=>reflect (w i) (u i))):=by
    rw [←rooted_reflection,reflect_update]
  rw [he,distanceCost_update] at hh
  exact hh

lemma regional_peak_lower (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (w u : S→SU2)
    (hmax : ∀v,regionalPrior n s A V S ξ v≤regionalPrior n s A V S ξ w) :
    regionalPrior n s A V S ξ w*Real.exp (-2*s*distanceCost u w)≤regionalPrior n s A V S ξ u := by
  have hp:=regionalPrior_pos n s A hA V S ξ
  simpa only [mul_assoc] using (lower_of_reflection (hp w) (hp u).le (hmax _) (by
    simpa only [mul_assoc] using regionalPrior_reflection n hs A hA V S ξ u w))

lemma regional_peak_partition_lower (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (w : S→SU2)
    (hmax : ∀v,regionalPrior n s A V S ξ v≤regionalPrior n s A V S ξ w) :
    regionalPrior n s A V S ξ w*Thermal.laplace (2*s)^S.card≤
      ∫u : S→SU2,regionalPrior n s A V S ξ u := by
  simpa only [Fintype.card_coe] using haar_peak_partition_lower (2*s) (regionalPrior n s A V S ξ) w
    (fun u=>by simpa only [neg_mul] using regional_peak_lower n hs A hA V S ξ w u hmax)

theorem exists_regional_peak (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) :
    ∃w : S→SU2,
      (∀u,regionalPrior n s A V S ξ u≤regionalPrior n s A V S ξ w) ∧
      (∀u,regionalPrior n s A V S ξ w*Real.exp (-2*s*distanceCost u w)≤regionalPrior n s A V S ξ u) ∧
      regionalPrior n s A V S ξ w*Thermal.laplace (2*s)^S.card≤
        ∫u : S→SU2,regionalPrior n s A V S ξ u := by
  obtain ⟨w,_,hm⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (regionalPrior n s A V S ξ).continuous.continuousOn
  have hh:=fun u=>hm (Set.mem_univ u)
  exact ⟨w,hh,(fun u=>regional_peak_lower n hs A hA V S ξ w u hh),
    regional_peak_partition_lower n hs A hA V S ξ w hh⟩

open SU2WilsonAveragedClassical SU2WilsonAveragedNormalizer WilsonKernelGlobalBudget
open WilsonKernelCurvedComparison WilsonActionTaylor SU2WilsonAveragedCurvature
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedHessian

private lemma kernelCorrection_le_two_mul {s : ℝ} (hs : 0≤s) : kernelCorrection s≤2*s := by
  have hp (v : SU2) : Real.exp (-s)≤weight s (1:ℍ) v:=by
    have h : -1≤pairing v (1:ℍ):=by
      have hh:=abs_pairing_le v (1:ℍ)
      norm_num only [norm_one] at hh
      exact (abs_le.mp hh).1
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left h hs]
  have hi:=integral_mono (integrable_const _) (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
    (weight s (1:ℍ)).continuous) hp
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hi
  have hl:=Real.log_le_log (Real.exp_pos (-s)) hi
  rw [Real.log_exp] at hl
  change -s≤Real.log (Z s (1:ℍ)) at hl
  unfold kernelCorrection
  linarith only [hl]

lemma relative_kernel_upper {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (v : SU2) :
    relativeKernelCost s q v≤2*s*(1-pairing v q) := by
  rw [relativeKernelCost_eq]
  have hR:=(radialRemainder_le_chord (s:=s) (norm_nonneg q) hq).trans
    (mul_le_mul_of_nonneg_right (kernelCorrection_le_two_mul hs) (sub_nonneg.mpr hq))
  have hp:=mul_nonneg hs (sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le v q)))
  nlinarith only [hR,hp]

private lemma average_potential (P : SU2WilsonAveragedCurvature.PathIndex→SU2) :
    1-pairing 1 (average (fun i=>quaternion (P i)))=
      (1/32:ℝ)*(∑i,‖quaternion (P i)-1‖^2) := by
  simp only [SU2WilsonAveragedCurvature.average,pairing,inner_smul_right,inner_sum,quaternion_one,
    norm_quaternion_sub_one_sq,Thermal.potential_eq,scalar_eq_quaternion_re]
  have hh : (∑i : SU2WilsonAveragedCurvature.PathIndex,inner ℝ (1:ℍ) (quaternion (P i)))=
      ∑i : SU2WilsonAveragedCurvature.PathIndex,(quaternion (P i)).re:=by
    apply sum_congr rfl
    intro i _
    simp [Quaternion.inner_def]
  rw [hh]
  simp only [mul_sub,mul_one,mul_sum,sum_sub_distrib,sum_const,card_univ,SU2WilsonAveragedCurvature.PathIndex,
    MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

private lemma relative_path_kernel_cell_upper {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U W : Field (doubleIndex n)) (l : Link 4 n) :
    relativeKernelCost s (average (fun i=>quaternion (path U l i*(path W l i)⁻¹))) 1≤
      (s/16)*(∑i,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2) := by
  have h:=relative_kernel_upper hs (average (fun i=>quaternion (path U l i*(path W l i)⁻¹)))
    (norm_average_le_one _ (fun i=>(norm_quaternion _).le)) 1
  rw [average_potential] at h
  have hb (i : SU2WilsonAveragedCurvature.PathIndex) : ‖quaternion (path U l i*(path W l i)⁻¹)-1‖≤
      pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i:=by
    rw [norm_relative_chord]
    have hh:=norm_word_difference (averagedPathPairs U W l i)
    rwa [(averagedPathPairs_values U W l i).1,(averagedPathPairs_values U W l i).2,averagedPathPairs_budget] at hh
  have hh:=sum_le_sum (s:=univ) (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
  have hx:=mul_le_mul_of_nonneg_left hh (show 0≤s/16 by positivity)
  nlinarith only [h,hx]

lemma relative_path_kernel_upper {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U W : Field (doubleIndex n)) :
    (∑l : Link 4 n,relativeKernelCost s
      (average (fun i=>quaternion (path U l i*(path W l i)⁻¹))) 1)≤
      256*s*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2) := by
  have hp:=relative_path_kernel_cell_upper hs U W
  have ht:=sum_le_sum (s:=univ) (fun l _=>hp l)
  simp only [←mul_sum] at ht
  have hb:=sum_pathBudget_sq_le (fun e : Link 4 (doubleIndex n)=>‖quaternion (U e)-quaternion (W e)‖)
  change (∑l : Link 4 n,∑i : SU2WilsonAveragedCurvature.PathIndex,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2)≤
    2056*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2) at hb
  have hx:=mul_le_mul_of_nonneg_left hb (show 0≤s/16 by positivity)
  have hz : 0≤s*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2):=by positivity
  nlinarith only [ht,hx,hz]
private lemma relativeScore_reflect (w u : SU2) : relativeScore (reflect w u) w= -relativeScore u w := by
  have he : reflect w u*w⁻¹=(u*w⁻¹)⁻¹:=by unfold reflect;group
  unfold relativeScore
  rw [he,SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.im_star]

private lemma cellFirstResponse_reflect {n : ℕ} (s : ℝ) (U W : Field (doubleIndex n))
    (V : SU2) (l : Link 4 n) :
    cellFirstResponse s (fun e=>reflect (W e) (U e)) W V l= -cellFirstResponse s U W V l := by
  have hc (t : ℝ) : WilsonFlatKineticComparison.leftVariation W
      (fun e=>relativeScore (reflect (W e) (U e)) (W e)) t=
      WilsonFlatKineticComparison.leftVariation W (fun e=>relativeScore (U e) (W e)) (-t):=by
    funext e
    simp only [WilsonFlatKineticComparison.leftVariation,relativeScore_reflect,map_neg,smul_neg,neg_smul]
  have h1:=hasDerivAt_cellFirstResponse s U W V l
  have h2:=hasDerivAt_cellFirstResponse s (fun e=>reflect (W e) (U e)) W V l
  simp_rw [hc] at h2
  have hd:=h1.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  simpa only [neg_zero,mul_neg,mul_one] using h2.unique hd

lemma next_cost_first_upper {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U W : Field (doubleIndex n)) (V : Field n)
    (hW : ∀l i,‖quaternion (path W l i*(V l)⁻¹)-1‖≤1/16) :
    (∑l : Link 4 n,(relativeKernelCost s (mean U l) (V l)-relativeKernelCost s (mean W l) (V l)-
      cellFirstResponse s U W (V l) l))≤
      (2:ℝ)^88*(s+1)*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2) := by
  have hh:=lattice_curved_comparison hs (le_refl (1/16:ℝ)) U W V hW
  have hu:=relative_path_kernel_upper hs U W
  have hz : relativeKernelCost s 1 1=0:=by simp [relativeKernelCost]
  simp only [hz,add_zero,sum_sub_distrib] at hh ⊢
  have hb:=(le_abs_self _).trans hh
  have hD : 0≤∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith only [hb,hu,mul_nonneg hs hD,hD]

private lemma reflect_chord (w u : SU2) :
    ‖quaternion (reflect w u)-quaternion w‖=‖quaternion u-quaternion w‖ := by
  have he : reflect w u*w⁻¹=(u*w⁻¹)⁻¹:=by unfold reflect;group
  rw [←norm_relative_chord,he,SU2WilsonAveragedLinearization.quaternion_inv_star]
  simpa only [star_sub,star_one,norm_relative_chord] using norm_star (quaternion (u*w⁻¹)-1)

private lemma kernel_reflection_of_cost_upper {n : ℕ} (s D : ℝ)
    (U W : Field (doubleIndex n)) (V : Field n)
    (hcost : (∑l : Link 4 n,relativeKernelCost s (mean U l) (V l))+
      (∑l : Link 4 n,relativeKernelCost s (mean (fun e=>reflect (W e) (U e)) l) (V l))-
      2*(∑l : Link 4 n,relativeKernelCost s (mean W l) (V l))≤D) :
    (SU2WilsonAveragedBlock.density n s (V,W))^2≤Real.exp D*
      SU2WilsonAveragedBlock.density n s (V,U)*
        SU2WilsonAveragedBlock.density n s (V,fun e=>reflect (W e) (U e)) := by
  have hu:=hcost
  simp_rw [sum_relativeKernelCost_eq_log_density] at hu
  have hlog : Real.log (SU2WilsonAveragedBlock.density n s (V,W))+
      Real.log (SU2WilsonAveragedBlock.density n s (V,W))≤D+
      (Real.log (SU2WilsonAveragedBlock.density n s (V,U))+
        Real.log (SU2WilsonAveragedBlock.density n s (V,fun e=>reflect (W e) (U e)))):=by
    change -Real.log (SU2WilsonAveragedBlock.density n s (V,U))+_+
      (-Real.log (SU2WilsonAveragedBlock.density n s (V,fun e=>reflect (W e) (U e)))+_)-
      2*(-Real.log (SU2WilsonAveragedBlock.density n s (V,W))+_)≤D at hu
    linarith only [hu]
  have he:=Real.exp_le_exp.mpr hlog
  simpa only [Real.exp_add,Real.exp_log (density_pos n s (V,W)),Real.exp_log (density_pos n s (V,U)),
    Real.exp_log (density_pos n s (V,fun e=>reflect (W e) (U e))),pow_two,mul_assoc] using he

lemma next_kernel_reflection {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U W : Field (doubleIndex n)) (V : Field n)
    (hW : ∀l i,‖quaternion (path W l i*(V l)⁻¹)-1‖≤1/16) :
    (SU2WilsonAveragedBlock.density n s (V,W))^2≤
      Real.exp ((2:ℝ)^89*(s+1)*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2))*
        SU2WilsonAveragedBlock.density n s (V,U)*
          SU2WilsonAveragedBlock.density n s (V,fun e=>reflect (W e) (U e)) := by
  let U':=fun e=>reflect (W e) (U e)
  have h1:=next_cost_first_upper hs U W V hW
  have h2:=next_cost_first_upper hs U' W V hW
  simp only [U',cellFirstResponse_reflect,sub_neg_eq_add,reflect_chord,sum_sub_distrib,sum_add_distrib] at h2
  simp only [sum_sub_distrib] at h1
  have hu : (∑l : Link 4 n,relativeKernelCost s (mean U l) (V l))+
      (∑l : Link 4 n,relativeKernelCost s (mean U' l) (V l))-
      2*(∑l : Link 4 n,relativeKernelCost s (mean W l) (V l))≤
      (2:ℝ)^89*(s+1)*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2):=by
    nlinarith only [h1,h2]
  exact kernel_reflection_of_cost_upper s _ U W V hu

lemma chord_mass_eq_distance {ι : Type} [Fintype ι] (U W : ι→SU2) :
    (∑e,‖quaternion (U e)-quaternion (W e)‖^2)=2*distanceCost U W := by
  simp only [←norm_relative_chord,norm_quaternion_sub_one_sq,distanceCost,mul_sum]

open SU2WilsonAveragedRegional

private lemma cell_kernel_symmetric_upper {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U W : Field (doubleIndex n)) (V : SU2) (l : Link 4 n)
    (hW : ∀i,‖quaternion (path W l i*V⁻¹)-1‖≤1/16) :
    relativeKernelCost s (mean U l) V+
      relativeKernelCost s (mean (fun e=>reflect (W e) (U e)) l) V-
        2*relativeKernelCost s (mean W l) V≤
      (2:ℝ)^77*(s+1)*(∑i,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2) := by
  let U':=fun e=>reflect (W e) (U e)
  have h1:=(le_abs_self _).trans (cell_curved_comparison hs (le_refl (1/16:ℝ)) U W V l hW)
  have h2:=(le_abs_self _).trans (cell_curved_comparison hs (le_refl (1/16:ℝ)) U' W V l hW)
  have hu:=relative_path_kernel_cell_upper hs U W l
  have hu':=relative_path_kernel_cell_upper hs U' W l
  have hz : relativeKernelCost s 1 1=0:=by simp [relativeKernelCost]
  simp only [hz,add_zero] at h1 h2
  simp only [U',cellFirstResponse_reflect,reflect_chord] at h2 hu'
  have hM : 0≤∑i : SU2WilsonAveragedCurvature.PathIndex,
      (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith only [h1,h2,hu,hu',mul_nonneg hs hM,hM]

private lemma untouched_kernel (n : ℕ) (s : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→SU2) (l : Link 4 n)
    (hl : Sum.inr l∉touching n 0 S) :
    relativeKernelCost s (mean (rootedSection n V (Function.updateFinset ξ S u)) l) (V l)=
      relativeKernelCost s (mean (rootedSection n V ξ) l) (V l) := by
  have hm:=mean_rootedSection_depends n V l (Function.updateFinset ξ S u) ξ (by
    intro i hi
    have his : i∉S:=by
      intro his
      apply hl
      exact mem_filter.mpr ⟨mem_univ _,⟨i,mem_inter.mpr ⟨hi,his⟩⟩⟩
    simp only [Function.updateFinset,dite_eq_right his])
  exact congrArg (fun q : ℍ=>relativeKernelCost s q (V l)) hm

def jointPeakScale (s : ℝ) : ℝ:=(2:ℝ)^94*(s+1)
lemma jointPeakScale_pos {s : ℝ} (hs : 0≤s) : 0<jointPeakScale s:=by unfold jointPeakScale;positivity

lemma current_peak_scale_thermal {βStart β : ℝ} (hβ : 1≤β) (hwindow : βStart/2≤β) :
    jointPeakScale (4*βStart)≤(2:ℝ)^98*β := by
  unfold jointPeakScale
  nlinarith only [hβ,hwindow]

lemma haar_cap_upper {ι : Type} [Fintype ι] (g : C(ι→SU2,ℝ)) (a g0 : ℝ) (z : ι→SU2)
    (hcap : ∀u,g u≤g0*Real.exp (-a*distanceCost u z)) :
    (∫u : ι→SU2,g u)≤g0*Thermal.laplace a^Fintype.card ι := by
  have h:=integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume g.continuous)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (continuous_scaled_distanceCost a g0 z)) hcap
  rwa [integral_const_mul,integral_exp_distanceCost] at h

set_option maxRecDepth 4096
open WilsonKernelGlobalJets Mettapedia.Analysis.DirectionalTaylor
open scoped ContDiff

/-- A nonzero mean suffices for a width-linear global Taylor envelope.
The fluctuating center may vanish, and the retained group element is arbitrary. -/
lemma relative_kernel_annular_remainder {s : ℝ} (hs : 0≤s) (q r : ℍ)
    (hr : (3/4:ℝ)≤‖r‖) (hr1 : ‖r‖≤1) (hq : ‖q‖≤1) (v : SU2) :
    |relativeKernelCost s q v-relativeKernelCost s r v-
      fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v) r (q-r)|≤
        (2:ℝ)^60*(s+1)*‖q-r‖^2 := by
  let F:=fun a : ℍ=>relativeKernelCost s a v
  have hF : ContDiff ℝ ω F:=WilsonConditionalThird.analytic_relativeKernelCost s v
  let d:=q-r
  have hG : ContDiff ℝ ω (fun a : ℍ=>F (r+a)):=hF.comp (contDiff_const.add contDiff_id)
  by_cases hd : ‖d‖≤1/4
  · have hline (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
        (1/2:ℝ)≤‖r+t • d‖ ∧ ‖r+t • d‖≤1 := by
      have htd : ‖t • d‖≤1/4 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)).trans (by simpa using hd)
      have htlow : ‖r‖≤‖r+t • d‖+‖t • d‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (r+t • d) (t • d)
      constructor
      · linarith only [hr,htd,htlow]
      · have he : r+t • d=(1-t) • r+t • q := by dsimp only [d];module
        rw [he]
        calc
          _≤‖(1-t) • r‖+‖t • q‖:=norm_add_le _ _
          _=(1-t)*‖r‖+t*‖q‖:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
          _≤(1-t)*1+t*1:=add_le_add
            (mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hq ht.1)
          _=1:=by ring
    have hh:=quadratic_taylor_remainder_le (fun a : ℍ=>F (r+a)) hG d
      (K:=(2:ℝ)^60*(s+1)*‖d‖^2) (fun t ht=>by
        rw [iteratedFDeriv_comp_add_left]
        have hj:=relativeKernelCost_high_jet hs (r+t • d) (hline t ht).1 (hline t ht).2 v 2 (by omega) (by omega)
        have hm:=(iteratedFDeriv ℝ 2 F (r+t • d)).le_opNorm (fun _ : Fin 2=>d)
        simp only [Real.norm_eq_abs,Fin.prod_univ_two] at hm
        exact hm.trans ((mul_le_mul_of_nonneg_right hj (mul_nonneg (norm_nonneg d) (norm_nonneg d))).trans_eq (by ring)))
    simp only [add_zero,fderiv_comp_add_left] at hh
    have he : r+d=q:=by dsimp only [d];abel
    rw [he] at hh
    change |F q-F r-fderiv ℝ F r d|≤_ at hh ⊢
    have hz : 0≤(2:ℝ)^60*(s+1)*‖d‖^2:=by positivity
    have ht : (2:ℝ)^60*(s+1)*‖d‖^2/2≤(2:ℝ)^60*(s+1)*‖d‖^2:=by linarith only [hz]
    exact hh.trans ht
  · have hl : |F q-F r|≤2*s*‖d‖ := by
      have hh:=Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x (_ : x∈(Set.univ : Set ℍ))=>hF.differentiable (by simp) x)
        (fun x _=>relativeKernelCost_first_bound s x v) convex_univ (Set.mem_univ r) (Set.mem_univ q)
      simpa only [Real.norm_eq_abs,abs_of_nonneg hs] using hh
    have hg : |fderiv ℝ F r d|≤2*s*‖d‖ := by
      have hh:=(fderiv ℝ F r).le_opNorm d
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (by simpa only [abs_of_nonneg hs] using relativeKernelCost_first_bound s r v) (norm_nonneg d))
    have hbound : |F q-F r-fderiv ℝ F r d|≤4*s*‖d‖:=
      (abs_sub _ _).trans ((add_le_add hl hg).trans_eq (by ring))
    have hds : ‖d‖≤4*‖d‖^2:=by have hh:=lt_of_not_ge hd;nlinarith only [hh]
    have hc : 16*s≤(2:ℝ)^60*(s+1):=by nlinarith only [hs]
    exact hbound.trans ((mul_le_mul_of_nonneg_left hds (by positivity : 0≤4*s)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖d‖)]))

private lemma avg_norm_sum (a : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    ‖average a‖≤∑i,‖a i‖ := by
  have h:=average_norm_le a
  have hn : 0≤∑i,‖a i‖:=sum_nonneg (fun _ _=>norm_nonneg _)
  exact h.trans (by nlinarith only [hn])

private lemma path_linear_error {n : ℕ} (U W : Field (doubleIndex n))
    (l : Link 4 n) (i : SU2WilsonAveragedCurvature.PathIndex) :
    ‖quaternion (path U l i)-quaternion (path W l i)-
      averagedPathFineScore U W l i*quaternion (path W l i)‖≤
        (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2/2 := by
  have h:=norm_word_first_remainder (averagedPathPairs U W l i)
  rw [(averagedPathPairs_values U W l i).1,(averagedPathPairs_values U W l i).2,
    averagedPathPairs_budget] at h
  exact h

private lemma mean_delta_budget {n : ℕ} (U W : Field (doubleIndex n))
    (l : Link 4 n) (v : SU2) :
    ‖mean U l*quaternion v⁻¹-mean W l*quaternion v⁻¹‖≤
      ∑i : SU2WilsonAveragedCurvature.PathIndex,
        pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i := by
  change ‖average (fun i=>quaternion (path U l i))*quaternion v⁻¹-
    average (fun i=>quaternion (path W l i))*quaternion v⁻¹‖≤_
  rw [←SU2WilsonAveragedCurvature.average_mul_const,←SU2WilsonAveragedCurvature.average_mul_const,←SU2WilsonAveragedCurvature.average_sub]
  apply (avg_norm_sum _).trans
  apply sum_le_sum
  intro i _
  rw [←sub_mul,norm_mul,norm_quaternion,mul_one]
  have h:=norm_word_difference (averagedPathPairs U W l i)
  rw [(averagedPathPairs_values U W l i).1,(averagedPathPairs_values U W l i).2,
    averagedPathPairs_budget] at h
  exact h

private lemma mean_linear_error {n : ℕ} (U W : Field (doubleIndex n))
    (l : Link 4 n) (v : SU2) :
    ‖mean U l*quaternion v⁻¹-mean W l*quaternion v⁻¹-
      average (fun i=>averagedPathFineScore U W l i*quaternion (path W l i*v⁻¹))‖≤
        ∑i : SU2WilsonAveragedCurvature.PathIndex,
          (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2 := by
  have he : mean U l*quaternion v⁻¹-mean W l*quaternion v⁻¹-
      average (fun i=>averagedPathFineScore U W l i*quaternion (path W l i*v⁻¹))=
      average (fun i=>(quaternion (path U l i)-quaternion (path W l i)-
        averagedPathFineScore U W l i*quaternion (path W l i))*quaternion v⁻¹) := by
    change average (fun i=>quaternion (path U l i))*quaternion v⁻¹-
      average (fun i=>quaternion (path W l i))*quaternion v⁻¹-_= _
    rw [←SU2WilsonAveragedCurvature.average_mul_const,←SU2WilsonAveragedCurvature.average_mul_const,←SU2WilsonAveragedCurvature.average_sub,←SU2WilsonAveragedCurvature.average_sub]
    congr 1
    funext i
    simp only [quaternion_mul,sub_mul,mul_assoc]
  rw [he]
  apply (avg_norm_sum _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,norm_quaternion,mul_one]
  exact (path_linear_error U W l i).trans (half_le_self (sq_nonneg _))

/-- Global kernel comparison with an annular background mean, arbitrary
retained field and unrestricted fluctuating field. All normalizers remain. -/
lemma annular_cell_first_upper {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U W : Field (doubleIndex n)) (l : Link 4 n) (v : SU2)
    (hW : (3/4:ℝ)≤‖mean W l‖) :
    relativeKernelCost s (mean U l) v-relativeKernelCost s (mean W l) v-
      cellFirstResponse s U W v l≤(2:ℝ)^66*(s+1)*
        ∑i : SU2WilsonAveragedCurvature.PathIndex,
          (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2 := by
  let q:=mean U l*quaternion v⁻¹
  let r:=mean W l*quaternion v⁻¹
  let z:=average (fun i=>averagedPathFineScore U W l i*quaternion (path W l i*v⁻¹))
  let D:=fun i : SU2WilsonAveragedCurvature.PathIndex=>
    pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i
  let M:=∑i,D i^2
  have hM : 0≤M:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hr : (3/4:ℝ)≤‖r‖:=by simpa only [r,norm_mul,norm_quaternion,mul_one] using hW
  have hr1 : ‖r‖≤1:=by simpa only [r,norm_mul,norm_quaternion,mul_one] using norm_mean_le W l
  have hq : ‖q‖≤1:=by simpa only [q,norm_mul,norm_quaternion,mul_one] using norm_mean_le U l
  have hdelta : ‖q-r‖≤∑i,D i:=mean_delta_budget U W l v
  have hd0 : 0≤∑i,D i:=by
    exact (norm_nonneg (q-r)).trans hdelta
  have hd : ‖q-r‖^2≤16*M := by
    have hsquare:=mul_self_le_mul_self (norm_nonneg (q-r)) hdelta
    have hc : (∑i,D i)^2≤16*M := by
      simpa [M,SU2WilsonAveragedCurvature.PathIndex,MaxwellAveragedBlock.Cell] using
        sq_sum_le_card_mul_sum_sq (s:=univ) (f:=D)
    have hh : ‖q-r‖^2≤(∑i,D i)^2:=by simpa only [←pow_two] using hsquare
    exact hh.trans hc
  have hz : ‖q-r-z‖≤M:=mean_linear_error U W l v
  let L:=fderiv ℝ (fun a : ℍ=>relativeKernelCost s a 1) r
  have hL : ‖L‖≤2*s:=by simpa only [L,abs_of_nonneg hs] using relativeKernelCost_first_bound s r 1
  have hb:=relative_kernel_annular_remainder hs q r hr hr1 hq 1
  have he : L (q-r)-L z=L (q-r-z):=(L.map_sub _ _).symm
  have hg : |L (q-r)-L z|≤2*s*M := by
    rw [he]
    have hh:=L.le_opNorm (q-r-z)
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul hL hz (norm_nonneg _) (by positivity))
  rw [relativeKernelCost_retained_frame s (mean U l) v,relativeKernelCost_retained_frame s (mean W l) v]
  change relativeKernelCost s q 1-relativeKernelCost s r 1-L z≤_
  have hsplit : relativeKernelCost s q 1-relativeKernelCost s r 1-L z=
      (relativeKernelCost s q 1-relativeKernelCost s r 1-L (q-r))+(L (q-r)-L z) := by ring
  rw [hsplit]
  have hh:=add_le_add ((le_abs_self _).trans hb) ((le_abs_self _).trans hg)
  have hbudget:=mul_le_mul_of_nonneg_left hd (by positivity : 0≤(2:ℝ)^60*(s+1))
  have hc : (2:ℝ)^60*(s+1)*(16*M)+2*s*M≤(2:ℝ)^66*(s+1)*M := by
    nlinarith only [hM,mul_nonneg hs hM]
  exact hh.trans (add_le_add hbudget (le_refl (2*s*M)) |>.trans hc)

private lemma annular_cell_symmetric_upper {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U W : Field (doubleIndex n)) (v : SU2) (l : Link 4 n)
    (hW : (3/4:ℝ)≤‖mean W l‖) :
    relativeKernelCost s (mean U l) v+
      relativeKernelCost s (mean (fun e=>reflect (W e) (U e)) l) v-
      2*relativeKernelCost s (mean W l) v≤(2:ℝ)^77*(s+1)*
        ∑i : SU2WilsonAveragedCurvature.PathIndex,
          (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2 := by
  have h1:=annular_cell_first_upper hs U W l v hW
  have h2:=annular_cell_first_upper hs (fun e=>reflect (W e) (U e)) W l v hW
  simp only [cellFirstResponse_reflect,reflect_chord,sub_neg_eq_add] at h2
  have hM : 0≤(s+1)*∑i : SU2WilsonAveragedCurvature.PathIndex,
      (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2:=by positivity
  nlinarith only [h1,h2,hM]

lemma next_kernel_regional_reflection_annular (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u w : S→SU2)
    (hW : ∀l,Sum.inr l∈touching n 0 S →
      (3/4:ℝ)≤‖mean (rootedSection n V (Function.updateFinset ξ S w)) l‖) :
    (SU2WilsonAveragedBlock.density n s (V,rootedSection n V (Function.updateFinset ξ S w)))^2≤
      Real.exp ((2:ℝ)^89*(s+1)*(∑e : Link 4 (doubleIndex n),
        ‖quaternion (rootedSection n V (Function.updateFinset ξ S u) e)-
          quaternion (rootedSection n V (Function.updateFinset ξ S w) e)‖^2))*
      SU2WilsonAveragedBlock.density n s (V,rootedSection n V (Function.updateFinset ξ S u))*
      SU2WilsonAveragedBlock.density n s (V,fun e=>reflect
        (rootedSection n V (Function.updateFinset ξ S w) e) (rootedSection n V (Function.updateFinset ξ S u) e)) := by
  let U:=rootedSection n V (Function.updateFinset ξ S u)
  let W:=rootedSection n V (Function.updateFinset ξ S w)
  let U':=fun e=>reflect (W e) (U e)
  have href : U'=rootedSection n V (Function.updateFinset ξ S (fun i=>reflect (w i) (u i))):=by
    rw [show U'=(fun e=>reflect (rootedSection n V (Function.updateFinset ξ S w) e)
      (rootedSection n V (Function.updateFinset ξ S u) e)) from rfl,←rooted_reflection,reflect_update]
  have hp (l : Link 4 n) : relativeKernelCost s (mean U l) (V l)+relativeKernelCost s (mean U' l) (V l)-
      2*relativeKernelCost s (mean W l) (V l)≤(2:ℝ)^77*(s+1)*
      (∑i,(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2):=by
    by_cases hl : Sum.inr l∈touching n 0 S
    · exact annular_cell_symmetric_upper hs U W (V l) l (hW l hl)
    · have hu:=untouched_kernel n s V S ξ u l hl
      have hw:=untouched_kernel n s V S ξ w l hl
      have hu':=untouched_kernel n s V S ξ (fun i=>reflect (w i) (u i)) l hl
      change relativeKernelCost s (mean U l) (V l)=_ at hu
      change relativeKernelCost s (mean W l) (V l)=_ at hw
      rw [←href] at hu'
      rw [hu,hw,hu']
      have hM : 0≤∑i : SU2WilsonAveragedCurvature.PathIndex,
        (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
      nlinarith only [hM,mul_nonneg (show 0≤(2:ℝ)^77*(s+1) by positivity) hM]
  have ht:=sum_le_sum (s:=univ) (fun l _=>hp l)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum] at ht
  have hb:=sum_pathBudget_sq_le (fun e : Link 4 (doubleIndex n)=>‖quaternion (U e)-quaternion (W e)‖)
  change (∑l : Link 4 n,∑i : SU2WilsonAveragedCurvature.PathIndex,
    (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2)≤
    2056*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2) at hb
  apply kernel_reflection_of_cost_upper s _ U W V
  have hx:=mul_le_mul_of_nonneg_left hb (show 0≤(2:ℝ)^77*(s+1) by positivity)
  have hz : 0≤(s+1)*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2):=by positivity
  nlinarith only [ht,hx,hz]


lemma current_reflection_annular (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u w : S→SU2)
    (hW : ∀l,Sum.inr l∈touching n 0 S →
      (3/4:ℝ)≤‖mean (rootedSection n V (Function.updateFinset ξ S w)) l‖) :
    (WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w))^2≤
      Real.exp (jointPeakScale s*distanceCost u w)*
        WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S u)*
        WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S (fun i=>reflect (w i) (u i))) := by
  let P:=regionalPrior n s A V S ξ
  let K : (S→SU2)→ℝ:=fun v=>SU2WilsonAveragedBlock.density n s
    (V,rootedSection n V (Function.updateFinset ξ S v))
  let F : (S→SU2)→ℝ:=fun v=>WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S v)
  let u':=fun i=>reflect (w i) (u i)
  have h1:=regionalPrior_reflection n hs A hA V S ξ u w
  change (P w)^2≤Real.exp (2*s*distanceCost u w)*P u*P u' at h1
  have h2:=next_kernel_regional_reflection_annular n hs V S ξ u w hW
  rw [chord_mass_eq_distance,rooted_distanceCost,distanceCost_update] at h2
  have he : (fun e=>reflect (rootedSection n V (Function.updateFinset ξ S w) e)
      (rootedSection n V (Function.updateFinset ξ S u) e))=
      rootedSection n V (Function.updateFinset ξ S u'):=by
    rw [←rooted_reflection,reflect_update]
  rw [he] at h2
  change (K w)^2≤Real.exp ((2:ℝ)^89*(s+1)*(2*distanceCost u w))*K u*K u' at h2
  have hk (v : S→SU2) : 0<K v:=density_pos n s _
  have hp (v : S→SU2) : 0<P v:=regionalPrior_pos n s A hA V S ξ v
  have hh:=mul_le_mul h1 h2 (sq_nonneg (K w))
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hp u).le) (hp u').le)
  have hf (v : S→SU2) : F v=P v*K v:=rfl
  have hz : (F w)^2≤Real.exp ((2*s+(2:ℝ)^90*(s+1))*distanceCost u w)*F u*F u':=by
    simp only [hf]
    have he : Real.exp (2*s*distanceCost u w)*Real.exp ((2:ℝ)^89*(s+1)*(2*distanceCost u w))=
        Real.exp ((2*s+(2:ℝ)^90*(s+1))*distanceCost u w):=by
      rw [←Real.exp_add]
      congr 1
      ring
    rw [←he]
    convert hh using 1 <;> first | rfl | ring_nf
  have hcoef : 2*s+(2:ℝ)^90*(s+1)≤jointPeakScale s:=by
    unfold jointPeakScale
    nlinarith only [hs]
  exact hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef (distanceCost_nonneg u w)))
      (WilsonRegionalMinimum.currentWeight_pos n s A hA V _).le)
    (WilsonRegionalMinimum.currentWeight_pos n s A hA V _).le)


lemma current_peak_lower_annular (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (w u : S→SU2)
    (hmax : ∀v,WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S v)≤
      WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w))
    (hW : ∀l,Sum.inr l∈touching n 0 S →
      (3/4:ℝ)≤‖mean (rootedSection n V (Function.updateFinset ξ S w)) l‖) :
    WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w)*
      Real.exp (-jointPeakScale s*distanceCost u w)≤
        WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S u) := by
  have hh:=current_reflection_annular n hs A hA V S ξ u w hW
  have hp:=WilsonRegionalMinimum.currentWeight_pos n s A hA V
  have he : 2*(jointPeakScale s*distanceCost u w/2)=jointPeakScale s*distanceCost u w:=by ring
  have hz:=lower_of_reflection (t:=jointPeakScale s*distanceCost u w/2) (hp _) (hp _).le (hmax _) (by rwa [he])
  simpa only [show -2*(jointPeakScale s*distanceCost u w/2)= -jointPeakScale s*distanceCost u w by ring] using hz


theorem current_peak_partition_lower_annular (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (w : S→SU2)
    (hmax : ∀v,WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S v)≤
      WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w))
    (hW : ∀l,Sum.inr l∈touching n 0 S →
      (3/4:ℝ)≤‖mean (rootedSection n V (Function.updateFinset ξ S w)) l‖) :
    WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w)*
      Thermal.laplace (jointPeakScale s)^S.card≤
        ∫u : S→SU2,WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S u) := by
  let F : C(S→SU2,ℝ):=(WilsonRegionalMinimum.currentWeight n s A V).comp
    ⟨Function.updateFinset ξ S,WilsonPinnedIntegral.continuous_updateFinset ξ S⟩
  simpa only [Fintype.card_coe,F,ContinuousMap.comp_apply,ContinuousMap.coe_mk] using haar_peak_partition_lower (jointPeakScale s) F w
    (fun u=>current_peak_lower_annular n hs A hA V S ξ w u hmax hW)




/-- Compatibility with the earlier, stronger path-alignment hypothesis. -/
lemma mean_annulus_of_path_alignment {n : ℕ} (W : Field (doubleIndex n))
    (v : SU2) (l : Link 4 n)
    (hW : ∀i,‖quaternion (path W l i*v⁻¹)-1‖≤1/16) :
    (3/4:ℝ)≤‖mean W l‖ := by
  have he : average (fun i : SU2WilsonAveragedCurvature.PathIndex=>quaternion (path W l i*v⁻¹)-1)=
      mean W l*quaternion v⁻¹-1 := by
    rw [SU2WilsonAveragedCurvature.average_sub,SU2WilsonAveragedCurvature.average_const]
    simp only [quaternion_mul,SU2WilsonAveragedCurvature.average_mul_const]
    rfl
  have h:=average_norm_le (fun i : SU2WilsonAveragedCurvature.PathIndex=>quaternion (path W l i*v⁻¹)-1)
  have hh:=sum_le_sum (s:=univ) (fun i _=>hW i)
  norm_num only [sum_const,card_univ,SU2WilsonAveragedCurvature.PathIndex,
    MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  rw [he] at h
  have hsmall : ‖mean W l*quaternion v⁻¹-1‖≤1/16:=by nlinarith only [h,hh]
  have hl:=norm_sub_le (mean W l*quaternion v⁻¹) (mean W l*quaternion v⁻¹-1)
  simp only [sub_sub_cancel,norm_one,norm_mul,norm_quaternion,mul_one] at hl
  linarith only [hl,hsmall]

lemma next_kernel_regional_reflection (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u w : S→SU2)
    (hW : ∀l,Sum.inr l∈touching n 0 S → ∀i,
      ‖quaternion (path (rootedSection n V (Function.updateFinset ξ S w)) l i*(V l)⁻¹)-1‖≤1/16) :
    (SU2WilsonAveragedBlock.density n s (V,rootedSection n V (Function.updateFinset ξ S w)))^2≤
      Real.exp ((2:ℝ)^89*(s+1)*(∑e : Link 4 (doubleIndex n),
        ‖quaternion (rootedSection n V (Function.updateFinset ξ S u) e)-
          quaternion (rootedSection n V (Function.updateFinset ξ S w) e)‖^2))*
      SU2WilsonAveragedBlock.density n s (V,rootedSection n V (Function.updateFinset ξ S u))*
      SU2WilsonAveragedBlock.density n s (V,fun e=>reflect
        (rootedSection n V (Function.updateFinset ξ S w) e) (rootedSection n V (Function.updateFinset ξ S u) e)) := by
  apply next_kernel_regional_reflection_annular n hs V S ξ u w
  intro l hl
  exact mean_annulus_of_path_alignment _ (V l) l (hW l hl)

lemma current_reflection (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u w : S→SU2)
    (hW : ∀l,Sum.inr l∈touching n 0 S → ∀i,
      ‖quaternion (path (rootedSection n V (Function.updateFinset ξ S w)) l i*(V l)⁻¹)-1‖≤1/16) :
    (WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w))^2≤
      Real.exp (jointPeakScale s*distanceCost u w)*
        WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S u)*
        WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S (fun i=>reflect (w i) (u i))) := by
  apply current_reflection_annular n hs A hA V S ξ u w
  intro l hl
  exact mean_annulus_of_path_alignment _ (V l) l (hW l hl)

lemma current_peak_lower (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (w u : S→SU2)
    (hmax : ∀v,WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S v)≤
      WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w))
    (hW : ∀l,Sum.inr l∈touching n 0 S → ∀i,
      ‖quaternion (path (rootedSection n V (Function.updateFinset ξ S w)) l i*(V l)⁻¹)-1‖≤1/16) :
    WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w)*
      Real.exp (-jointPeakScale s*distanceCost u w)≤
        WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S u) := by
  apply current_peak_lower_annular n hs A hA V S ξ w u hmax
  intro l hl
  exact mean_annulus_of_path_alignment _ (V l) l (hW l hl)

theorem current_peak_partition_lower (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (w : S→SU2)
    (hmax : ∀v,WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S v)≤
      WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w))
    (hW : ∀l,Sum.inr l∈touching n 0 S → ∀i,
      ‖quaternion (path (rootedSection n V (Function.updateFinset ξ S w)) l i*(V l)⁻¹)-1‖≤1/16) :
    WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S w)*
      Thermal.laplace (jointPeakScale s)^S.card≤
        ∫u : S→SU2,WilsonRegionalMinimum.currentWeight n s A V (Function.updateFinset ξ S u) := by
  apply current_peak_partition_lower_annular n hs A hA V S ξ w hmax
  intro l hl
  exact mean_annulus_of_path_alignment _ (V l) l (hW l hl)


lemma current_peak_partition_comparison (n : ℕ) {βStart β κ : ℝ}
    (hβ : 1≤β) (hwindow : βStart/2≤β) (hβStart : β≤βStart) (hκ : 0<κ) (hκ1 : κ≤1)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (w : S→SU2)
    (hmax : ∀v,WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S v)≤
      WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S w))
    (hW : ∀l,Sum.inr l∈touching n 0 S → ∀i,
      ‖quaternion (path (rootedSection n V (Function.updateFinset ξ S w)) l i*(V l)⁻¹)-1‖≤1/16)
    (g : C(S→SU2,ℝ)) (g0 : ℝ) (hg0 : 0≤g0) (z : S→SU2)
    (hcap : ∀u,g u≤g0*Real.exp (-(κ*β)*distanceCost u z)) :
    WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S w)*(∫u : S→SU2,g u)≤
      g0*((2:ℝ)^98/κ)^(8*S.card)*
        (∫u : S→SU2,WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S u)) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hstart : 0≤4*βStart:=by linarith only [hβ,hβStart]
  let b:=jointPeakScale (4*βStart)
  have hbp : 0<b:=jointPeakScale_pos hstart
  have hab : κ*β≤b:=by
    have hk:κ*β≤β:=by nlinarith only [hκ1,hβ0]
    have hb:β≤b:=by unfold b jointPeakScale;nlinarith only [hβ,hβStart]
    exact hk.trans hb
  have hr : b/(κ*β)≤(2:ℝ)^98/κ:=by
    apply (div_le_div_iff₀ (mul_pos hκ hβ0) hκ).mpr
    have hb:=current_peak_scale_thermal hβ hwindow
    change b≤(2:ℝ)^98*β at hb
    nlinarith only [mul_le_mul_of_nonneg_right hb hκ.le]
  have hl:=Thermal.laplace_le_ratio_pow_mul (mul_pos hκ hβ0) hab
  have hp:Thermal.laplace (κ*β)≤(((2:ℝ)^98/κ)^8)*Thermal.laplace b:=
    hl.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hbp.le (mul_pos hκ hβ0).le) hr 8) (Thermal.laplace_pos b).le)
  have hg:=haar_cap_upper g (κ*β) g0 z hcap
  simp only [Fintype.card_coe] at hg
  have hx:=pow_le_pow_left₀ (Thermal.laplace_pos (κ*β)).le hp S.card
  rw [mul_pow,←pow_mul] at hx
  have hn:=current_peak_partition_lower n hstart A hA V S ξ w hmax hW
  have hf:=WilsonRegionalMinimum.currentWeight_pos n (4*βStart) A hA V (Function.updateFinset ξ S w)
  calc
    _≤WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S w)*
        (g0*Thermal.laplace (κ*β)^S.card):=mul_le_mul_of_nonneg_left hg hf.le
    _≤WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S w)*
        (g0*((((2:ℝ)^98/κ)^(8*S.card))*Thermal.laplace b^S.card)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hg0) hf.le
    _=(g0*((2:ℝ)^98/κ)^(8*S.card))*(WilsonRegionalMinimum.currentWeight n (4*βStart) A V
        (Function.updateFinset ξ S w)*Thermal.laplace b^S.card):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hn (mul_nonneg hg0 (pow_nonneg (by positivity) _))

/-- Entropy after the exact source-induced minimum shift; the global cap remains explicit. -/
theorem current_source_centered_entropy (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1)
    {βStart β : ℝ} (hβ : 1≤β) (hwindow : βStart/2≤β) (hβStart : β≤βStart)
    (n j : ℕ) (t : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (w z : S→SU2)
    (hmax : ∀v,WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S v)≤
      WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S w))
    (hW : ∀l,Sum.inr l∈touching n 0 S → ∀i,
      ‖quaternion (path (rootedSection n V (Function.updateFinset ξ S w)) l i*(V l)⁻¹)-1‖≤1/16)
    (hcap : ∀u,WilsonRegionalMinimum.regionalSource n j (4*βStart) β t A V T S ξ u≤
      WilsonRegionalMinimum.regionalSource n j (4*βStart) β t A V T S ξ z*
        Real.exp (-(κ*β)*distanceCost u z)) :
    Real.log (∫u : S→SU2,WilsonRegionalMinimum.regionalSource n j (4*βStart) β t A V T S ξ u)-
      Real.log (∫u : S→SU2,WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S u))-
      (Real.log (WilsonRegionalMinimum.regionalSource n j (4*βStart) β t A V T S ξ z)-
        Real.log (WilsonRegionalMinimum.currentWeight n (4*βStart) A V (Function.updateFinset ξ S w)))≤
      (8*Real.log ((2:ℝ)^98/κ))*(S.card:ℝ) := by
  let F : C(S→SU2,ℝ):=(WilsonRegionalMinimum.currentWeight n (4*βStart) A V).comp
    ⟨Function.updateFinset ξ S,WilsonPinnedIntegral.continuous_updateFinset ξ S⟩
  let G:=WilsonRegionalMinimum.regionalSource n j (4*βStart) β t A V T S ξ
  have hp (u : S→SU2) : 0<F u:=WilsonRegionalMinimum.currentWeight_pos n (4*βStart) A hA V _
  have hg (u : S→SU2) : 0<G u:=WilsonRegionalMinimum.regionalSource_pos n j (4*βStart) β t A hA V T S ξ u
  have hF : 0<∫u : S→SU2,F u:=partition_pos volume F hp
  have hG : 0<∫u : S→SU2,G u:=partition_pos volume G hg
  have hb : 0<(2:ℝ)^98/κ:=by positivity
  have hh:=current_peak_partition_comparison n hβ hwindow hβStart hκ hκ1 A hA V S ξ w hmax hW
    G (G z) (hg z).le z hcap
  change F w*(∫u : S→SU2,G u)≤G z*((2:ℝ)^98/κ)^(8*S.card)*(∫u : S→SU2,F u) at hh
  have hl:=Real.log_le_log (mul_pos (hp w) hG) hh
  rw [Real.log_mul (hp w).ne' hG.ne',
    Real.log_mul (mul_pos (hg z) (pow_pos hb _)).ne' hF.ne',
    Real.log_mul (hg z).ne' (pow_pos hb _).ne',Real.log_pow] at hl
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hl
  change Real.log (∫u : S→SU2,G u)-Real.log (∫u : S→SU2,F u)-
    (Real.log (G z)-Real.log (F w))≤_
  nlinarith only [hl]

/-- Every finite Wilson prefix uses the same peak/entropy constants. -/
theorem wilson_current_source_centered_entropy (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1)
    {βStart β : ℝ} (hβ : 1≤β) (hwindow : βStart/2≤β) (hβStart : β≤βStart)
    (n h j : ℕ) (t : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (w z : S→SU2)
    (hmax : ∀v,WilsonRegionalMinimum.currentWeight n (4*βStart) (WilsonRegionalMinimum.wilsonPrefix n h βStart) V
      (Function.updateFinset ξ S v)≤WilsonRegionalMinimum.currentWeight n (4*βStart)
        (WilsonRegionalMinimum.wilsonPrefix n h βStart) V (Function.updateFinset ξ S w))
    (hW : ∀l,Sum.inr l∈touching n 0 S → ∀i,
      ‖quaternion (path (rootedSection n V (Function.updateFinset ξ S w)) l i*(V l)⁻¹)-1‖≤1/16)
    (hcap : ∀u,WilsonRegionalMinimum.regionalSource n j (4*βStart) β t
      (WilsonRegionalMinimum.wilsonPrefix n h βStart) V T S ξ u≤
      WilsonRegionalMinimum.regionalSource n j (4*βStart) β t
        (WilsonRegionalMinimum.wilsonPrefix n h βStart) V T S ξ z*Real.exp (-(κ*β)*distanceCost u z)) :
    Real.log (∫u : S→SU2,WilsonRegionalMinimum.regionalSource n j (4*βStart) β t
      (WilsonRegionalMinimum.wilsonPrefix n h βStart) V T S ξ u)-
      Real.log (∫u : S→SU2,WilsonRegionalMinimum.currentWeight n (4*βStart)
        (WilsonRegionalMinimum.wilsonPrefix n h βStart) V (Function.updateFinset ξ S u))-
      (Real.log (WilsonRegionalMinimum.regionalSource n j (4*βStart) β t
          (WilsonRegionalMinimum.wilsonPrefix n h βStart) V T S ξ z)-
        Real.log (WilsonRegionalMinimum.currentWeight n (4*βStart)
          (WilsonRegionalMinimum.wilsonPrefix n h βStart) V (Function.updateFinset ξ S w)))≤
      (8*Real.log ((2:ℝ)^98/κ))*(S.card:ℝ) :=
  current_source_centered_entropy κ hκ hκ1 hβ hwindow hβStart n j t _
    (WilsonRegionalMinimum.wilsonPrefix_pos n h βStart) V T S ξ w z hmax hW hcap

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedPeak
