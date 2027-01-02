import Mettapedia.QuantumTheory.YangMills.WilsonKernelOutputResponse

/-!
# Fisher control under the actual generated Wilson law

Output Haar rotations give a fresh score estimate at each normalized kernel.
The input density may be any strictly positive continuous density, including
an actual finite Wilson integration history. No input convexity is required.
The retained field is integrated under its full generated law.

The result concerns averaged output scores. A pointwise retained-background
conditional reserve, local curvature-source ratios, spatial decay and
preservation of the nonlinear effective form require separate estimates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedFisher
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonBlockElimination

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rotation (a : ι→Frame) (c : ι→ℝ) (t : ℝ) (v : ι→SU2) : ι→SU2 :=
  fun i=>flow (a i) (c i*t)*v i

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma rotation_zero (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) :
    rotation a c 0 v=v :=by ext i;simp [rotation]

omit [Fintype ι] [DecidableEq ι] in
@[fun_prop] lemma continuous_rotation (a : ι→Frame) (c : ι→ℝ) :
    Continuous (fun p : ℝ×(ι→SU2)=>rotation a c p.1 p.2) :=by
  unfold rotation;fun_prop

def productDensity (s : ℝ) (q : ι→ℍ) (v : ι→SU2) : ℝ :=∏i,rho s (q i) (v i)

def productScore (s : ℝ) (q : ι→ℍ) (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) : ℝ :=
  ∑i,c i*score s (a i) (q i) (v i)

def productContact (s : ℝ) (q : ι→ℍ) (c : ι→ℝ) (v : ι→SU2) : ℝ :=
  s*∑i,c i^2*pairing (v i) (q i)

omit [DecidableEq ι] in
@[fun_prop] lemma continuous_productDensity (s : ℝ) :
    Continuous (fun p : (ι→ℍ)×(ι→SU2)=>productDensity s p.1 p.2) :=by
  have hc (i : ι) : Continuous (fun p : (ι→ℍ)×(ι→SU2)=>rho s (p.1 i) (p.2 i)) := by
    have h : Continuous (fun p : (ι→ℍ)×(ι→SU2)=>((s,p.1 i),p.2 i)):=by fun_prop
    have hr := SU2WilsonAveragedKernel.continuous_rho.comp h
    exact hr
  have h := continuous_finsetProd (Finset.univ : Finset ι) (fun i _ => hc i)
  exact h

omit [DecidableEq ι] in
@[fun_prop] lemma continuous_productScore (s : ℝ) (a : ι→Frame) (c : ι→ℝ) :
    Continuous (fun p : (ι→ℍ)×(ι→SU2)=>productScore s p.1 a c p.2) :=by
  unfold productScore score tangentPair
  fun_prop

omit [DecidableEq ι] in
@[fun_prop] lemma continuous_productContact (s : ℝ) (c : ι→ℝ) :
    Continuous (fun p : (ι→ℍ)×(ι→SU2)=>productContact s p.1 c p.2) :=by
  unfold productContact pairing;fun_prop

omit [DecidableEq ι] in
lemma productDensity_pos (s : ℝ) (q : ι→ℍ) (v : ι→SU2) :
    0<productDensity s q v:=Finset.prod_pos (fun _ _=>rho_pos _ _ _)

omit [DecidableEq ι] in
lemma integral_productDensity (s : ℝ) (q : ι→ℍ) :
    (∫v : ι→SU2,productDensity s q v)=1 :=by
  unfold productDensity
  rw [volume_pi,integral_fintype_prod_eq_prod (μ:=fun _ : ι=>(volume : Measure SU2))]
  simp only [integral_rho,Finset.prod_const_one]

private lemma ci {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y→ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma hasDerivAt_rho_rotation (s : ℝ) (q : ℍ) (a : Frame) (c t : ℝ) (v : SU2) :
    HasDerivAt (fun r : ℝ=>rho s q (flow a (c*r)*v))
      (rho s q (flow a (c*t)*v)*(c*score s a q (flow a (c*t)*v))) t :=by
  have h0 : HasDerivAt (fun r : ℝ=>rho s q (flow a r*(flow a (c*t)*v)))
      (rho s q (flow a (c*t)*v)*mark s a.1 q (flow a (c*t)*v)) (c*(t-t)):=by
    simpa only [sub_self,mul_zero] using hasDerivAt_rho_flow s a q (flow a (c*t)*v)
  have h:=h0.comp t (h := fun r => c * (r - t)) (((hasDerivAt_id t).sub_const t).const_mul c)
  have he (r : ℝ) : flow a (c*(r-t))*(flow a (c*t)*v)=flow a (c*r)*v :=by
    rw [←mul_assoc,←flow_add]
    rw [show c*(r-t)+c*t=c*r by ring]
  simp only [Function.comp_def, he, mark_generator, mul_one] at h
  have hmul (x y : ℝ) : x*y*c = x*(c*y) := by ring
  rw [hmul] at h
  exact h

lemma hasDerivAt_productDensity (s : ℝ) (q : ι→ℍ) (a : ι→Frame) (c : ι→ℝ)
    (v : ι→SU2) (t : ℝ) :
    HasDerivAt (fun r=>productDensity s q (rotation a c r v))
      (productDensity s q (rotation a c t v)*productScore s q a c (rotation a c t v)) t :=by
  have h:=HasDerivAt.fun_finsetProd (u:=univ)
    (fun i _=>hasDerivAt_rho_rotation s (q i) (a i) (c i) t (v i))
  convert! h using 1
  simp only [smul_eq_mul,productDensity,productScore,rotation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he:=Finset.prod_erase_mul (s:=univ) (fun k=>rho s (q k) (flow (a k) (c k*t)*v k)) (Finset.mem_univ i)
  nlinarith only [congrArg (fun x : ℝ=>x*(c i*score s (a i) (q i) (flow (a i) (c i*t)*v i))) he]

lemma hasDerivAt_productScore (s : ℝ) (q : ι→ℍ) (a : ι→Frame) (c : ι→ℝ)
    (v : ι→SU2) (t : ℝ) :
    HasDerivAt (fun r=>productScore s q a c (rotation a c r v))
      (-productContact s q c (rotation a c t v)) t :=by
  have hd (i : ι) : HasDerivAt (fun r : ℝ=>c i*score s (a i) (q i) (flow (a i) (c i*r)*v i))
      (-s*c i^2*pairing (flow (a i) (c i*t)*v i) (q i)) t :=by
    simp_rw [score,tangentPair_flow]
    have hu := ((Real.hasDerivAt_sin (c i*t)).comp t ((hasDerivAt_id t).const_mul (c i))).neg
    have hv := (Real.hasDerivAt_cos (c i*t)).comp t ((hasDerivAt_id t).const_mul (c i))
    have hh := ((hu.mul_const (pairing (v i) (q i))).add
      (hv.mul_const (tangentPair (a i) (q i) (v i)))).const_mul s |>.const_mul (c i)
    convert! hh using 1
    simp only [pairing_flow]
    ring
  have h:=HasDerivAt.fun_sum (fun i (_ : i∈(univ : Finset ι))=>hd i)
  convert! h using 1
  simp only [productContact,Finset.mul_sum,Finset.sum_neg_distrib,neg_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [rotation]
  ring

lemma kernel_score_mean_zero (s : ℝ) (q : ι→ℍ) (a : ι→Frame) (c : ι→ℝ) :
    (∫v : ι→SU2,productDensity s q v*productScore s q a c v)=0 :=by
  let f (t : ℝ) (v : ι→SU2):=productDensity s q (rotation a c t v)
  let r (t : ℝ) (v : ι→SU2):=f t v*productScore s q a c (rotation a c t v)
  have hc : Continuous (fun p : ℝ×(ι→SU2)=>(q,rotation a c p.1 p.2)):=continuous_const.prodMk (continuous_rotation a c)
  have hf : Continuous f.uncurry :=by
    convert! (continuous_productDensity (ι:=ι) s).comp hc using 1
  have hr : Continuous r.uncurry :=by
    convert! ((continuous_productDensity (ι:=ι) s).comp hc).mul ((continuous_productScore s a c).comp hc) using 1
  have h : HasDerivAt (fun t : ℝ=>∫v : ι→SU2,f t v) (∫v : ι→SU2,r 0 v) 0 :=
    Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
      (volume : Measure (ι→SU2)) f r hf hr (fun t v=>hasDerivAt_productDensity s q a c v t) 0
  have he (t : ℝ) : (∫v,f t v)=1 :=by
    change (∫v : ι→SU2,productDensity s q ((fun i=>flow (a i) (c i*t))*v))=1
    rw [integral_mul_left_eq_self,integral_productDensity]
  simp_rw [he] at h
  simpa only [r,f,rotation_zero] using h.unique (hasDerivAt_const 0 1)

/-- The complete product kernel keeps all cross-link terms in its Fisher identity. -/
theorem kernel_fisher_identity (s : ℝ) (q : ι→ℍ) (a : ι→Frame) (c : ι→ℝ) :
    (∫v : ι→SU2,productDensity s q v*(productScore s q a c v)^2)=
      ∫v : ι→SU2,productDensity s q v*productContact s q c v :=by
  let f (t : ℝ) (v : ι→SU2):=productDensity s q (rotation a c t v)*productScore s q a c (rotation a c t v)
  let r (t : ℝ) (v : ι→SU2):=productDensity s q (rotation a c t v)*
    ((productScore s q a c (rotation a c t v))^2-productContact s q c (rotation a c t v))
  have hc : Continuous (fun p : ℝ×(ι→SU2)=>(q,rotation a c p.1 p.2)):=continuous_const.prodMk (continuous_rotation a c)
  have hD:=((continuous_productDensity (ι:=ι) s).comp hc)
  have hS:=((continuous_productScore s a c).comp hc)
  have hC:=((continuous_productContact s c).comp hc)
  have hd (t : ℝ) (v : ι→SU2) : HasDerivAt (fun u=>f u v) (r t v) t :=by
    convert! (hasDerivAt_productDensity s q a c v t).mul (hasDerivAt_productScore s q a c v t) using 1
    dsimp [r];ring
  have h:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure (ι→SU2)) f r (hD.mul hS) (hD.mul ((hS.pow 2).sub hC)) hd 0
  have he (t : ℝ) : (∫v,f t v)=0 :=by
    change (∫v : ι→SU2,productDensity s q ((fun i=>flow (a i) (c i*t))*v)*
      productScore s q a c ((fun i=>flow (a i) (c i*t))*v))=0
    exact (integral_mul_left_eq_self (fun v : ι→SU2=>productDensity s q v*productScore s q a c v)
      (fun i=>flow (a i) (c i*t))).trans (kernel_score_mean_zero s q a c)
  simp_rw [he] at h
  have hz:=h.unique (hasDerivAt_const 0 0)
  simp only [r,rotation_zero,mul_sub] at hz
  have hp : Continuous (fun v : ι→SU2=>(q,v)):=continuous_const.prodMk continuous_id
  have hi1 : Integrable (fun v : ι→SU2=>productDensity s q v*(productScore s q a c v)^2) volume:=
    ci _ (by convert! ((continuous_productDensity (ι:=ι) s).comp hp).mul (((continuous_productScore s a c).comp hp).pow 2) using 1)
  have hi2 : Integrable (fun v : ι→SU2=>productDensity s q v*productContact s q c v) volume:=
    ci _ (by convert! ((continuous_productDensity (ι:=ι) s).comp hp).mul ((continuous_productContact s c).comp hp) using 1)
  rw [integral_sub hi1 hi2] at hz
  exact sub_eq_zero.mp hz

/-- A sharp source-mass bound, with no support-size or volume multiplier. -/
theorem kernel_fisher_le {s : ℝ} (hs : 0≤s) (q : ι→ℍ) (hq : ∀i,‖q i‖≤1)
    (a : ι→Frame) (c : ι→ℝ) :
    (∫v : ι→SU2,productDensity s q v*(productScore s q a c v)^2)≤s*∑i,c i^2 :=by
  rw [kernel_fisher_identity]
  have hb (v : ι→SU2) : productContact s q c v≤s*∑i,c i^2 :=by
    apply mul_le_mul_of_nonneg_left _ hs
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (sq_nonneg _) ((abs_le.mp ((abs_pairing_le _ _).trans (hq i))).2)
  have hp : Continuous (fun v : ι→SU2=>(q,v)):=continuous_const.prodMk continuous_id
  have hD:Continuous (productDensity s q):=by simpa only [Function.comp_def] using (continuous_productDensity (ι:=ι) s).comp hp
  have hC:Continuous (productContact s q c):=by simpa only [Function.comp_def] using (continuous_productContact s c).comp hp
  have hi1 : Integrable (fun v : ι→SU2=>productDensity s q v*productContact s q c v) volume:=ci _ (hD.mul hC)
  have hi2 : Integrable (fun v : ι→SU2=>productDensity s q v*(s*∑i,c i^2)) volume:=ci _ (hD.mul continuous_const)
  have hh:=integral_mono hi1 hi2
    (fun v=>mul_le_mul_of_nonneg_left (hb v) (productDensity_pos s q v).le)
  simpa only [integral_mul_const,integral_productDensity,one_mul] using hh

section Mixtures
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def outputKernel (s : ℝ) (Q : C(X,ι→ℍ)) :
    WilsonKernelTransport.Kernel (X:=X) (volume : Measure (ι→SU2)) where
  density:=⟨fun p=>productDensity s (Q p.2) p.1,by
    have h : Continuous (fun p : (ι→SU2)×X=>(Q p.2,p.1)):=by fun_prop
    simpa only [Function.comp_def] using (continuous_productDensity (ι:=ι) s).comp h⟩
  positive:=fun p=>productDensity_pos s (Q p.2) p.1
  normalized:=fun x=>integral_productDensity s (Q x)

def jointDensity (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) : C((ι→SU2)×X,ℝ):=
  WilsonKernelTransport.joint volume (outputKernel s Q) W

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma jointDensity_pos (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x) :
    ∀p,0<jointDensity s Q W p :=WilsonKernelTransport.joint_pos volume (outputKernel s Q) W hW

def completeScore (s : ℝ) (Q : C(X,ι→ℍ)) (a : ι→Frame) (c : ι→ℝ) : C((ι→SU2)×X,ℝ) :=
  ⟨fun p=>productScore s (Q p.2) a c p.1,by
    have h : Continuous (fun p : (ι→SU2)×X=>(Q p.2,p.1)):=by fun_prop
    simpa only [Function.comp_def] using (continuous_productScore s a c).comp h⟩

def generatedWeight (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) : C(ι→SU2,ℝ) :=
  WilsonKernelTransport.generated μ volume (outputKernel s Q) W

def generatedScore (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) : C(ι→SU2,ℝ) :=
  WilsonBlockElimination.project μ (jointDensity s Q W) (jointDensity_pos s Q W hW) (completeScore s Q a c)

def posteriorVariance (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) : C(ι→SU2,ℝ) :=
  fiberCovariance μ (jointDensity s Q W) (jointDensity_pos s Q W hW)
    (completeScore s Q a c) (completeScore s Q a c)

omit [Nonempty X] in
lemma joint_integral (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (F : C((ι→SU2)×X,ℝ)) :
    (∫p,jointDensity s Q W p*F p ∂volume.prod μ)=
      ∫x,W x*(∫v : ι→SU2,productDensity s (Q x) v*F (v,x)) ∂μ :=by
  have hi : Integrable (fun p : (ι→SU2)×X=>jointDensity s Q W p*F p) (volume.prod μ):=
    ci _ ((jointDensity s Q W).continuous.mul F.continuous)
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    change (∫v : ι→SU2,(W x*productDensity s (Q x) v)*F (v,x))=_
    simp_rw [mul_assoc]
    exact integral_const_mul _ _)

lemma complete_score_mean_zero (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ))
    (a : ι→Frame) (c : ι→ℝ) :
    expectation (volume.prod μ) (jointDensity s Q W) (completeScore s Q a c)=0 :=by
  unfold expectation
  rw [joint_integral]
  change (∫x,W x*(∫v : ι→SU2,productDensity s (Q x) v*productScore s (Q x) a c v) ∂μ)/_=0
  simp only [kernel_score_mean_zero,mul_zero,integral_zero,zero_div]

lemma generated_score_mean_zero (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) :
    expectation volume (generatedWeight μ s Q W) (generatedScore μ s Q W hW a c)=0 :=by
  rw [generatedScore,show generatedWeight μ s Q W=marginal μ (jointDensity s Q W) from rfl,
    expectation_project]
  exact complete_score_mean_zero μ s Q W a c

lemma complete_fisher_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ) :
    expectation (volume.prod μ) (jointDensity s Q W) ((completeScore s Q a c)^2)≤s*∑i,c i^2 :=by
  unfold expectation
  rw [joint_integral,show (∫p,jointDensity s Q W p ∂volume.prod μ)=∫x,W x ∂μ from
    WilsonKernelTransport.partition_joint μ volume (outputKernel s Q) W]
  apply (div_le_iff₀ (WilsonBlockElimination.partition_pos μ W hW)).mpr
  let H : C(X×(ι→SU2),ℝ):=⟨fun p=>productDensity s (Q p.1) p.2*(productScore s (Q p.1) a c p.2)^2,by
    have hp : Continuous (fun p : X×(ι→SU2)=>(Q p.1,p.2)):=
      (Q.continuous.comp continuous_fst).prodMk continuous_snd
    convert! ((continuous_productDensity (ι:=ι) s).comp hp).mul
      (((continuous_productScore s a c).comp hp).pow 2) using 1⟩
  have hi:Continuous (fun x : X=>∫v : ι→SU2,productDensity s (Q x) v*(productScore s (Q x) a c v)^2):=
    (marginal volume H).continuous
  have hh:=integral_mono (ci μ (W.continuous.mul hi)) (ci μ (W.continuous.mul continuous_const))
    (fun x=>mul_le_mul_of_nonneg_left (kernel_fisher_le hs (Q x) (hQ x) a c) (hW x).le)
  change (∫x,W x*(∫v : ι→SU2,productDensity s (Q x) v*(productScore s (Q x) a c v)^2) ∂μ)≤
    (∫x,W x*(s*∑i,c i^2) ∂μ) at hh
  rw [integral_mul_const] at hh
  simpa only [ContinuousMap.pow_apply,completeScore,ContinuousMap.coe_mk,mul_comm] using hh

/-- Fresh output Fisher control for the full generated density and any input law. -/
theorem generated_fisher_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ) :
    expectation volume (generatedWeight μ s Q W) ((generatedScore μ s Q W hW a c)^2)≤s*∑i,c i^2 :=by
  exact (expectation_project_sq_le volume μ (jointDensity s Q W) (jointDensity_pos s Q W hW)
    (completeScore s Q a c)).trans (complete_fisher_le μ hs Q hQ W hW a c)

/-- The posterior score variance is retained, not discarded by Jensen. -/
theorem fisher_deficit_identity (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) :
    expectation (volume.prod μ) (jointDensity s Q W) ((completeScore s Q a c)^2)=
      expectation volume (generatedWeight μ s Q W) ((generatedScore μ s Q W hW a c)^2)+
      expectation volume (generatedWeight μ s Q W) (posteriorVariance μ s Q W hW a c) :=by
  have h:=covariance_decomposition volume μ (jointDensity s Q W) (jointDensity_pos s Q W hW)
    (completeScore s Q a c) (completeScore s Q a c)
  change covariance (volume.prod μ) (jointDensity s Q W) _ _=
    covariance volume (generatedWeight μ s Q W) (generatedScore μ s Q W hW a c) (generatedScore μ s Q W hW a c)+
      expectation volume (generatedWeight μ s Q W) (posteriorVariance μ s Q W hW a c) at h
  simpa only [covariance,complete_score_mean_zero,generated_score_mean_zero,mul_zero,zero_mul,sub_zero,pow_two] using h

lemma posteriorVariance_nonneg (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) : 0≤posteriorVariance μ s Q W hW a c v :=
  covariance_self_nonneg μ ((jointDensity s Q W).curry v) ((completeScore s Q a c).curry v)
    (fun x=>jointDensity_pos s Q W hW (v,x))

theorem posterior_variance_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ) :
    expectation volume (generatedWeight μ s Q W) (posteriorVariance μ s Q W hW a c)≤s*∑i,c i^2 :=by
  have h:=complete_fisher_le μ hs Q hQ W hW a c
  rw [fisher_deficit_identity μ s Q W hW a c] at h
  have hn:=expectation_nonneg volume (generatedWeight μ s Q W) ((generatedScore μ s Q W hW a c)^2)
    (WilsonKernelTransport.generated_pos μ volume (outputKernel s Q) W hW)
    (fun v=>sq_nonneg (generatedScore μ s Q W hW a c v))
  linarith only [h,hn]

/-- The projected score is the derivative of the actual log generated density. -/
theorem generatedScore_is_log_derivative (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) :
    HasDerivAt (fun t=>Real.log (generatedWeight μ s Q W (rotation a c t v)))
      (generatedScore μ s Q W hW a c v) 0 :=by
  let f (t : ℝ) (x : X):=W x*productDensity s (Q x) (rotation a c t v)
  let r (t : ℝ) (x : X):=f t x*productScore s (Q x) a c (rotation a c t v)
  have hc:Continuous (fun p : ℝ×X=>(Q p.2,rotation a c p.1 v)):=
    (Q.continuous.comp continuous_snd).prodMk
      (by
        have h : Continuous (fun p : ℝ×X=>(p.1,v)):=continuous_fst.prodMk continuous_const
        have hrot := (continuous_rotation a c).comp h
        exact hrot)
  have hf:Continuous f.uncurry:=by
    have h := (W.continuous.comp (continuous_snd : Continuous (fun p : ℝ×X=>p.2))).mul
      ((continuous_productDensity (ι:=ι) s).comp hc)
    exact h
  have hr:Continuous r.uncurry:=by
    have h := hf.mul ((continuous_productScore s a c).comp hc)
    exact h
  have hd (t : ℝ) (x : X) : HasDerivAt (fun z=>f z x) (r t x) t :=by
    have h := (hasDerivAt_productDensity s (Q x) a c v t).const_mul (W x)
    rw [← mul_assoc] at h
    exact h
  have h:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ f r hf hr hd 0
  have hz : 0<∫x,f 0 x ∂μ:=by
    have hp:=WilsonKernelTransport.generated_pos μ volume (outputKernel s Q) W hW v
    change 0<∫x,W x*productDensity s (Q x) v ∂μ at hp
    simpa only [f,rotation_zero] using hp
  have hlog := h.log hz.ne'
  simp only [r, f, rotation_zero] at hlog
  exact hlog

end Mixtures

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths

/-- Fisher information along simultaneous output rotations, with the actual
generated partition retained. The derivative is that of the log density. -/
def fisherInformation (F : C(ι→SU2,ℝ)) (a : ι→Frame) (c : ι→ℝ) : ℝ :=
  (∫v : ι→SU2,F v*(deriv (fun t=>Real.log (F (rotation a c t v))) 0)^2)/(∫v,F v)

def actualCenters (n : ℕ) : C(Field (doubleIndex n),Link 4 n→ℍ) :=
  ⟨mean,continuous_pi (fun l=>continuous_mean l)⟩

lemma actual_kernel (n : ℕ) (s : ℝ) : outputKernel s (actualCenters n)=kernel n s :=rfl

lemma actual_generatedWeight (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ)) :
    generatedWeight volume s (actualCenters n) W=coarseDensity n s W :=rfl

theorem actual_generated_fisher_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (a : Link 4 n→Frame) (c : Link 4 n→ℝ) :
    fisherInformation (coarseDensity n s W) a c≤s*∑l,c l^2 :=by
  have he (V : Field n) : deriv (fun t=>Real.log (coarseDensity n s W (rotation a c t V))) 0=
      generatedScore volume s (actualCenters n) W hW a c V:=
    (generatedScore_is_log_derivative volume s (actualCenters n) W hW a c V).deriv
  unfold fisherInformation
  simp_rw [he]
  exact generated_fisher_le volume hs (actualCenters n) (fun U l=>norm_mean_le U l) W hW a c

/-- Every nonempty actual chain has the same last-kernel bound. No per-level
constant is propagated, and no generated input law is replaced. -/
theorem chain_fisher_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (a : Link 4 n→Frame) (c : Link 4 n→ℝ),
    fisherInformation (SU2WilsonAveragedChain.density n s (j+1) W) a c≤s*∑l,c l^2 :=by
  intro j
  induction j with
  | zero=>intro W hW a c;exact actual_generated_fisher_le hs n W hW a c
  | succ j ih=>
    intro W hW a c
    exact ih (coarseDensity (scaleIndex n (j+1)) s W)
      (coarseDensity_pos _ _ W hW) a c

/-- The frozen-width calibration gives a fresh thermal Fisher bound for the
actual Wilson starting density, uniformly before volume and finite depth. -/
theorem wilson_chain_fisher_thermal {β₀ β : ℝ} (hβ₀ : 0≤β₀) (hβ : β₀/2≤β)
    (n j : ℕ) (a : Link 4 n→Frame) (c : Link 4 n→ℝ) :
    fisherInformation (SU2WilsonAveragedChain.density n (4*β₀) (j+1)
      (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β₀)) a c≤8*β*∑l,c l^2 :=by
  have h:=chain_fisher_le (s:=4*β₀) (by positivity) n j
    (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β₀)
    (SU2WilsonAveragedBlock.wilsonDensity_pos _ _) a c
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hβ]) (sum_nonneg (fun _ _=>sq_nonneg _)))

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedFisher
