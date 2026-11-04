import Mettapedia.QuantumTheory.YangMills.WilsonKernelInputResponse

/-!
# Fisher control in a positive retained-field context

A positive weight on the output variables changes the Haar Ward identity by
its logarithmic derivative. Keeping that term gives fresh conditional Fisher
control for an arbitrary actual generated prior. The same weight and its
normalization occur on both sides; no comparison of partition functions is
assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalFisher
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonBlockElimination WilsonGeneratedFisher

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma ci {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y→ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A continuous logarithmic derivative along the fixed simultaneous Haar rotation. -/
def LogDerivative (a : ι→Frame) (c : ι→ℝ) (w b : C(ι→SU2,ℝ)) : Prop :=
  ∀t v, HasDerivAt (fun u=>w (rotation a c u v))
    (w (rotation a c t v)*b (rotation a c t v)) t

/-- Haar integration by parts permits any constant centering of the complete score. -/
theorem weighted_kernel_shifted_ward (s : ℝ) (q : ι→ℍ) (a : ι→Frame) (c : ι→ℝ)
    (w b : C(ι→SU2,ℝ)) (hb : LogDerivative a c w b) (m : ℝ) :
    (∫v : ι→SU2,w v*productDensity s q v*
      ((productScore s q a c v+b v)*(productScore s q a c v-m)-productContact s q c v))=0 :=by
  let f (t : ℝ) (v : ι→SU2):=w (rotation a c t v)*productDensity s q (rotation a c t v)*
    (productScore s q a c (rotation a c t v)-m)
  let r (t : ℝ) (v : ι→SU2):=w (rotation a c t v)*productDensity s q (rotation a c t v)*
    ((productScore s q a c (rotation a c t v)+b (rotation a c t v))*
      (productScore s q a c (rotation a c t v)-m)-productContact s q c (rotation a c t v))
  have hc : Continuous (fun p : ℝ×(ι→SU2)=>(q,rotation a c p.1 p.2)):=
    continuous_const.prodMk (continuous_rotation a c)
  have hD:=(continuous_productDensity (ι:=ι) s).comp hc
  have hS:=(continuous_productScore s a c).comp hc
  have hC:=(continuous_productContact s c).comp hc
  have hw:=w.continuous.comp (continuous_rotation a c)
  have hB:=b.continuous.comp (continuous_rotation a c)
  have hf:Continuous f.uncurry:=by convert! (hw.mul hD).mul (hS.sub continuous_const) using 1
  have hr:Continuous r.uncurry:=by convert! (hw.mul hD).mul (((hS.add hB).mul (hS.sub continuous_const)).sub hC) using 1
  have hd (t : ℝ) (v : ι→SU2) : HasDerivAt (fun u=>f u v) (r t v) t :=by
    convert! ((hb t v).mul (hasDerivAt_productDensity s q a c v t)).mul
      ((hasDerivAt_productScore s q a c v t).sub_const m) using 1
    dsimp only [r,Pi.mul_apply];ring
  have h:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure (ι→SU2)) f r hf hr hd 0
  have he (t : ℝ) : (∫v,f t v)=∫v,f 0 v :=by
    change (∫v : ι→SU2,w ((fun i=>flow (a i) (c i*t))*v)*
      productDensity s q ((fun i=>flow (a i) (c i*t))*v)*
      (productScore s q a c ((fun i=>flow (a i) (c i*t))*v)-m))=∫v,f 0 v
    exact (integral_mul_left_eq_self
      (fun v : ι→SU2=>w v*productDensity s q v*(productScore s q a c v-m))
      (fun i=>flow (a i) (c i*t))).trans (by simp only [f,rotation_zero])
  simp_rw [he] at h
  simpa only [r,rotation_zero] using h.unique (hasDerivAt_const 0 (∫v,f 0 v))

/-- The extra weight contributes its score with its sign retained. -/
theorem weighted_kernel_ward (s : ℝ) (q : ι→ℍ) (a : ι→Frame) (c : ι→ℝ)
    (w b : C(ι→SU2,ℝ)) (hb : LogDerivative a c w b) :
    (∫v : ι→SU2,w v*productDensity s q v*
      ((productScore s q a c v)^2+productScore s q a c v*b v-productContact s q c v))=0 :=by
  convert! weighted_kernel_shifted_ward s q a c w b hb 0 using 1
  congr 1;ext v;ring

/-- The next weight's forcing is explicit, with a volume-independent factor two. -/
theorem weighted_kernel_fisher_le {s : ℝ} (hs : 0≤s) (q : ι→ℍ) (hq : ∀i,‖q i‖≤1)
    (a : ι→Frame) (c : ι→ℝ) (w b : C(ι→SU2,ℝ)) (hw : ∀v,0<w v)
    (hb : LogDerivative a c w b) :
    (∫v : ι→SU2,w v*productDensity s q v*(productScore s q a c v)^2)≤
      (2*s*∑i,c i^2)*(∫v,w v*productDensity s q v)+
        ∫v,w v*productDensity s q v*(b v)^2 :=by
  let R (v : ι→SU2):=w v*productDensity s q v*
    ((productScore s q a c v)^2+productScore s q a c v*b v-productContact s q c v)
  have hp : Continuous (fun v : ι→SU2=>(q,v)):=continuous_const.prodMk continuous_id
  have hD:Continuous (productDensity s q):=by convert! (continuous_productDensity (ι:=ι) s).comp hp using 1
  have hS:Continuous (productScore s q a c):=by convert! (continuous_productScore s a c).comp hp using 1
  have hC:Continuous (productContact s q c):=by convert! (continuous_productContact s c).comp hp using 1
  have hR:Continuous R:=(w.continuous.mul hD).mul (((hS.pow 2).add (hS.mul b.continuous)).sub hC)
  have hcontact (v : ι→SU2) : productContact s q c v≤s*∑i,c i^2 :=by
    apply mul_le_mul_of_nonneg_left _ hs
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (sq_nonneg _) ((abs_le.mp ((abs_pairing_le _ _).trans (hq i))).2)
  have hm (v : ι→SU2) : w v*productDensity s q v*(productScore s q a c v)^2≤
      2*R v+(2*s*∑i,c i^2)*(w v*productDensity s q v)+w v*productDensity s q v*(b v)^2 :=by
    have hwD:=mul_pos (hw v) (productDensity_pos s q v)
    have h1:=mul_nonneg hwD.le (sq_nonneg (productScore s q a c v+b v))
    have h2:=mul_le_mul_of_nonneg_left (hcontact v) hwD.le
    dsimp only [R]
    nlinarith only [h1,h2]
  have hiR:Integrable (fun v=>2*R v) volume:=ci volume (continuous_const.mul hR)
  have hiD:Integrable (fun v=>(2*s*∑i,c i^2)*(w v*productDensity s q v)) volume:=
    ci volume (continuous_const.mul (w.continuous.mul hD))
  have hiB:=ci volume ((w.continuous.mul hD).mul (b.continuous.pow 2))
  have h:=integral_mono (ci volume ((w.continuous.mul hD).mul (hS.pow 2))) ((hiR.add hiD).add hiB) hm
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at h
  have he : (∫v : ι→SU2,2*R v+(2*s*∑i,c i^2)*(w v*productDensity s q v)+w v*productDensity s q v*(b v)^2)=
      2*(∫v,R v)+(2*s*∑i,c i^2)*(∫v,w v*productDensity s q v)+∫v,w v*productDensity s q v*(b v)^2:=by
    calc
      _=(∫v,2*R v+(2*s*∑i,c i^2)*(w v*productDensity s q v))+∫v,w v*productDensity s q v*(b v)^2:=by
        exact integral_add (hiR.add hiD) hiB
      _=((∫v,2*R v)+(∫v,(2*s*∑i,c i^2)*(w v*productDensity s q v)))+∫v,w v*productDensity s q v*(b v)^2:=by
        congr 1;exact integral_add hiR hiD
      _=_:=by rw [integral_const_mul,integral_const_mul]
  rw [he] at h
  have hz:(∫v,R v)=0:=weighted_kernel_ward s q a c w b hb
  simpa only [hz,mul_zero,zero_add] using h

section Mixtures
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [Nonempty X] [SecondCountableTopology X] in
/-- Multiplying by a boundary weight does not change the older-history posterior. -/
lemma project_context (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (w : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) (F : C((ι→SU2)×X,ℝ)) :
    project μ (jointDensity s Q W*lift w)
      (fun p=>mul_pos (jointDensity_pos s Q W hW p) (hw p.1)) F=
        project μ (jointDensity s Q W) (jointDensity_pos s Q W hW) F :=by
  ext v
  change (∫x,(jointDensity s Q W (v,x)*w v)*F (v,x) ∂μ)/
      (∫x,jointDensity s Q W (v,x)*w v ∂μ)=
    (∫x,jointDensity s Q W (v,x)*F (v,x) ∂μ)/(∫x,jointDensity s Q W (v,x) ∂μ)
  simp_rw [mul_right_comm (jointDensity s Q W (v,_)) (w v),integral_mul_const]
  exact mul_div_mul_right _ _ (hw v).ne'

omit [Nonempty X] in
theorem weighted_complete_fisher_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ)
    (w b : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) (hb : LogDerivative a c w b) :
    expectation (volume.prod μ) (jointDensity s Q W*lift w) ((completeScore s Q a c)^2)≤
      2*s*(∑i,c i^2)+expectation volume (generatedWeight μ s Q W*w) (b^2) :=by
  let D:=jointDensity s Q W*lift w
  have hD : ∀p,0<D p:=fun p=>mul_pos (jointDensity_pos s Q W hW p) (hw p.1)
  rw [show generatedWeight μ s Q W=marginal μ (jointDensity s Q W) from rfl,
    ←expectation_boundary_context volume μ (jointDensity s Q W) (jointDensity_pos s Q W hW) w (b^2) hw]
  change expectation (volume.prod μ) D ((completeScore s Q a c)^2)≤
    2*s*(∑i,c i^2)+expectation (volume.prod μ) D (lift (b^2))
  unfold expectation
  apply (div_le_iff₀ (WilsonBlockElimination.partition_pos (volume.prod μ) D hD)).mpr
  rw [add_mul,div_mul_cancel₀ _ (WilsonBlockElimination.partition_pos (volume.prod μ) D hD).ne']
  let A : C(X,ℝ):=marginal volume ⟨fun p : X×(ι→SU2)=>
    w p.2*productDensity s (Q p.1) p.2*(productScore s (Q p.1) a c p.2)^2,by
      have hp : Continuous (fun p : X×(ι→SU2)=>(Q p.1,p.2)):=by fun_prop
      convert! ((w.continuous.comp continuous_snd).mul ((continuous_productDensity (ι:=ι) s).comp hp)).mul
        (((continuous_productScore s a c).comp hp).pow 2) using 1⟩
  let Z : C(X,ℝ):=marginal volume ⟨fun p : X×(ι→SU2)=>w p.2*productDensity s (Q p.1) p.2,by
      have hp : Continuous (fun p : X×(ι→SU2)=>(Q p.1,p.2)):=by fun_prop
      convert! (w.continuous.comp continuous_snd).mul ((continuous_productDensity (ι:=ι) s).comp hp) using 1⟩
  let B : C(X,ℝ):=marginal volume ⟨fun p : X×(ι→SU2)=>w p.2*productDensity s (Q p.1) p.2*(b p.2)^2,by
      have hp : Continuous (fun p : X×(ι→SU2)=>(Q p.1,p.2)):=by fun_prop
      convert! ((w.continuous.comp continuous_snd).mul ((continuous_productDensity (ι:=ι) s).comp hp)).mul
        ((b.continuous.comp continuous_snd).pow 2) using 1⟩
  have h:=integral_mono (ci μ (W.continuous.mul A.continuous))
    (ci μ (W.continuous.mul ((continuous_const.mul Z.continuous).add B.continuous)))
    (fun x=>mul_le_mul_of_nonneg_left (weighted_kernel_fisher_le hs (Q x) (hQ x) a c w b hw hb) (hW x).le)
  have hA : (∫p,D p*((completeScore s Q a c)^2) p ∂volume.prod μ)=∫x,W x*A x ∂μ :=by
    have he : (fun p=>D p*((completeScore s Q a c)^2) p)=
      (fun p=>jointDensity s Q W p*(lift w*(completeScore s Q a c)^2 : C((ι→SU2)×X,ℝ)) p):=by
        ext p;change (jointDensity s Q W p*w p.1)*(completeScore s Q a c p)^2=
          jointDensity s Q W p*(w p.1*(completeScore s Q a c p)^2);ring
    rw [he,joint_integral]
    congr 1;ext x;congr 1
    change (∫v,productDensity s (Q x) v*(w v*(productScore s (Q x) a c v)^2))=_
    change (∫v,productDensity s (Q x) v*(w v*(productScore s (Q x) a c v)^2))=
      ∫v,w v*productDensity s (Q x) v*(productScore s (Q x) a c v)^2
    apply integral_congr_ae;exact ae_of_all _ (fun v=>by ring)
  have hZ : (∫p,D p ∂volume.prod μ)=∫x,W x*Z x ∂μ :=by
    rw [show (fun p=>D p)=(fun p=>jointDensity s Q W p*lift w p) from rfl,joint_integral]
    congr 1;ext x;congr 1
    change (∫v,productDensity s (Q x) v*w v)=_
    change (∫v,productDensity s (Q x) v*w v)=∫v,w v*productDensity s (Q x) v
    apply integral_congr_ae;exact ae_of_all _ (fun v=>mul_comm _ _)
  have hB : (∫p,D p*lift (b^2) p ∂volume.prod μ)=∫x,W x*B x ∂μ :=by
    have he : (fun p=>D p*lift (b^2) p)=
      (fun p=>jointDensity s Q W p*(lift w*lift (b^2) : C((ι→SU2)×X,ℝ)) p):=by
        ext p;change (jointDensity s Q W p*w p.1)*(b p.1)^2=
          jointDensity s Q W p*(w p.1*(b p.1)^2);ring
    rw [he,joint_integral]
    congr 1;ext x;congr 1
    change (∫v,productDensity s (Q x) v*(w v*(b v)^2))=_
    change (∫v,productDensity s (Q x) v*(w v*(b v)^2))=∫v,w v*productDensity s (Q x) v*(b v)^2
    apply integral_congr_ae;exact ae_of_all _ (fun v=>by ring)
  rw [hA,hZ,hB]
  have he : (∫x,W x*((2*s*∑i,c i^2)*Z x+B x) ∂μ)=
      (2*s*∑i,c i^2)*(∫x,W x*Z x ∂μ)+∫x,W x*B x ∂μ:=by
    simp_rw [mul_add,mul_left_comm (W _) (2*s*∑i,c i^2)]
    calc
      _=(∫x,(2*s*∑i,c i^2)*(W x*Z x) ∂μ)+∫x,W x*B x ∂μ:=by
        exact integral_add (ci μ (continuous_const.mul (W.continuous.mul Z.continuous)))
          (ci μ (W.continuous.mul B.continuous))
      _=_:=by rw [integral_const_mul]
  exact h.trans_eq he

omit [Nonempty X] in
/-- Conditional Fisher control of the actual prior, with the next forcing unpaid. -/
theorem weighted_generated_fisher_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ)
    (w b : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) (hb : LogDerivative a c w b) :
    expectation volume (generatedWeight μ s Q W*w) ((generatedScore μ s Q W hW a c)^2)≤
      2*s*(∑i,c i^2)+expectation volume (generatedWeight μ s Q W*w) (b^2) :=by
  have h:=expectation_project_sq_le volume μ (jointDensity s Q W*lift w)
    (fun p=>mul_pos (jointDensity_pos s Q W hW p) (hw p.1)) (completeScore s Q a c)
  rw [marginal_mul_lift,project_context μ s Q W hW w hw] at h
  exact h.trans (weighted_complete_fisher_le μ hs Q hQ W hW a c w b hw hb)

omit [Nonempty X] in
/-- Reweighting the retained field preserves the full posterior Fisher deficit. -/
theorem weighted_fisher_deficit (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) (w : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) :
    expectation (volume.prod μ) (jointDensity s Q W*lift w) ((completeScore s Q a c)^2)=
      expectation volume (generatedWeight μ s Q W*w) ((generatedScore μ s Q W hW a c)^2)+
      expectation volume (generatedWeight μ s Q W*w) (posteriorVariance μ s Q W hW a c) :=by
  rw [←WilsonBlockElimination.expectation_project volume μ (jointDensity s Q W*lift w)
    (fun p=>mul_pos (jointDensity_pos s Q W hW p) (hw p.1)),marginal_mul_lift,
      project_context μ s Q W hW w hw]
  have he : project μ (jointDensity s Q W) (jointDensity_pos s Q W hW) ((completeScore s Q a c)^2)=
      (generatedScore μ s Q W hW a c)^2+posteriorVariance μ s Q W hW a c:=by
    simp only [generatedScore,posteriorVariance,fiberCovariance,pow_two]
    ring
  rw [he,expectation_add]
  rfl

/-- The signed complete contact, before integrating the older history. -/
def completeContact (s : ℝ) (Q : C(X,ι→ℍ)) (c : ι→ℝ) : C((ι→SU2)×X,ℝ) :=
  ⟨fun p=>productContact s (Q p.2) c p.1,by
    have hp : Continuous (fun p : (ι→SU2)×X=>(Q p.2,p.1)):=by fun_prop
    convert! (continuous_productContact s c).comp hp using 1⟩

omit [Nonempty X] in
/-- The joint conditional law retains the exact centered Ward identity. -/
theorem weighted_complete_shifted_ward (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ))
    (a : ι→Frame) (c : ι→ℝ) (w b : C(ι→SU2,ℝ)) (hb : LogDerivative a c w b) (m : ℝ) :
    expectation (volume.prod μ) (jointDensity s Q W*lift w)
      ((completeScore s Q a c+lift b)*(completeScore s Q a c-m • 1)-completeContact s Q c)=0 :=by
  let D:=jointDensity s Q W*lift w
  let R : C((ι→SU2)×X,ℝ):=
    (completeScore s Q a c+lift b)*(completeScore s Q a c-m • 1)-completeContact s Q c
  change expectation (volume.prod μ) D R=0
  unfold expectation
  suffices hz : (∫p,D p*R p ∂volume.prod μ)=0 by rw [hz,zero_div]
  let H : C((ι→SU2)×X,ℝ):=lift w*R
  have he : (fun p=>D p*R p)=(fun p=>jointDensity s Q W p*H p):=by
    ext p;exact mul_assoc (jointDensity s Q W p) (w p.1) (R p)
  rw [he,joint_integral]
  have hz (x : X) : (∫v,productDensity s (Q x) v*H (v,x))=0:=by
    convert! weighted_kernel_shifted_ward s (Q x) a c w b hb m using 1
    congr 1;ext v
    change productDensity s (Q x) v*(w v*((productScore s (Q x) a c v+b v)*
      (productScore s (Q x) a c v-m*1)-productContact s (Q x) c v))=
      w v*productDensity s (Q x) v*((productScore s (Q x) a c v+b v)*
        (productScore s (Q x) a c v-m)-productContact s (Q x) c v)
    ring
  simp_rw [hz,mul_zero,integral_zero]

omit [Nonempty X] in
/-- Centering removes coherent means without discarding the covariance correction. -/
theorem weighted_complete_covariance_identity (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ))
    (a : ι→Frame) (c : ι→ℝ) (w b : C(ι→SU2,ℝ)) (hb : LogDerivative a c w b) :
    let D:=jointDensity s Q W*lift w
    let S:=completeScore s Q a c
    covariance (volume.prod μ) D S S+covariance (volume.prod μ) D S (lift b)=
      expectation (volume.prod μ) D (completeContact s Q c) :=by
  dsimp only
  let D:=jointDensity s Q W*lift w
  let S:=completeScore s Q a c
  let P:=expectationLinear (volume.prod μ) D
  have h:=weighted_complete_shifted_ward μ s Q W a c w b hb (P S)
  change P ((S+lift b)*(S-(P S) • 1)-completeContact s Q c)=0 at h
  simp only [mul_sub,add_mul,mul_smul_comm,mul_one,map_sub,map_add,map_smul,smul_eq_mul] at h
  change P (S*S)-P S*P S+(P (S*lift b)-P S*P (lift b))=P (completeContact s Q c)
  rw [mul_comm (lift b) S] at h
  linarith only [h]

omit [Nonempty X] in
/-- The same normalized conditional law is used for both centered fluctuations. -/
theorem weighted_complete_variance_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ)
    (w b : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) (hb : LogDerivative a c w b) :
    covariance (volume.prod μ) (jointDensity s Q W*lift w) (completeScore s Q a c) (completeScore s Q a c)≤
      2*s*(∑i,c i^2)+covariance volume (generatedWeight μ s Q W*w) b b :=by
  let D:=jointDensity s Q W*lift w
  have hD : ∀p,0<D p:=fun p=>mul_pos (jointDensity_pos s Q W hW p) (hw p.1)
  have h:=weighted_complete_covariance_identity μ s Q W a c w b hb
  have hY:=abs_covariance_le_variances (volume.prod μ) D (completeScore s Q a c) (lift b) hD
  have hC : expectation (volume.prod μ) D (completeContact s Q c)≤s*(∑i,c i^2):=by
    rw [←mul_one (s*(∑i,c i^2)),←expectation_one (volume.prod μ) D hD]
    change expectation (volume.prod μ) D (completeContact s Q c)≤s*(∑i,c i^2)*expectation (volume.prod μ) D 1
    rw [←expectation_const_mul]
    apply expectation_mono (volume.prod μ) _ _ _ hD
    intro p
    change s*(∑i,c i^2*pairing (p.1 i) (Q p.2 i))≤(s*(∑i,c i^2))*1
    rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ hs
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (sq_nonneg _) ((abs_le.mp ((abs_pairing_le _ _).trans (hQ p.2 i))).2)
  have he : covariance (volume.prod μ) D (lift b) (lift b)=covariance volume (generatedWeight μ s Q W*w) b b:=by
    unfold covariance
    rw [show lift b*lift b=lift (b*b) from rfl]
    simp only [D,expectation_boundary_context volume μ _ (jointDensity_pos s Q W hW) w _ hw]
    rfl
  rw [he] at hY
  have hl:=neg_abs_le (covariance (volume.prod μ) D (completeScore s Q a c) (lift b))
  dsimp only at h
  linarith only [h,hY,hC,hl]

omit [Nonempty X] in
/-- The posterior deficit is retained after subtracting the actual conditional means. -/
theorem weighted_variance_deficit (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) (w : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) :
    covariance (volume.prod μ) (jointDensity s Q W*lift w) (completeScore s Q a c) (completeScore s Q a c)=
      covariance volume (generatedWeight μ s Q W*w) (generatedScore μ s Q W hW a c) (generatedScore μ s Q W hW a c)+
      expectation volume (generatedWeight μ s Q W*w) (posteriorVariance μ s Q W hW a c) :=by
  have h:=weighted_fisher_deficit μ s Q W hW a c w hw
  have hm:=expectation_project volume μ (jointDensity s Q W*lift w)
    (fun p=>mul_pos (jointDensity_pos s Q W hW p) (hw p.1)) (completeScore s Q a c)
  rw [marginal_mul_lift,project_context μ s Q W hW w hw] at hm
  change expectation volume (generatedWeight μ s Q W*w) (generatedScore μ s Q W hW a c)=_ at hm
  simp only [covariance,←pow_two,←hm]
  linarith only [h]

omit [Nonempty X] in
/-- Fresh generated-score variance control with the centered next forcing explicit. -/
theorem weighted_generated_variance_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ)
    (w b : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) (hb : LogDerivative a c w b) :
    covariance volume (generatedWeight μ s Q W*w) (generatedScore μ s Q W hW a c) (generatedScore μ s Q W hW a c)≤
      2*s*(∑i,c i^2)+covariance volume (generatedWeight μ s Q W*w) b b :=by
  have h:=weighted_complete_variance_le μ hs Q hQ W hW a c w b hw hb
  rw [weighted_variance_deficit μ s Q W hW a c w hw] at h
  have hn:=expectation_nonneg volume (generatedWeight μ s Q W*w) (posteriorVariance μ s Q W hW a c)
    (fun v=>mul_pos (marginal_pos μ _ (jointDensity_pos s Q W hW) v) (hw v))
    (fun v=>by
      change 0≤covariance μ ((jointDensity s Q W).curry v) ((completeScore s Q a c).curry v)
        ((completeScore s Q a c).curry v)
      exact covariance_self_nonneg μ _ _ (fun x=>jointDensity_pos s Q W hW (v,x)))
  linarith only [h,hn]

end Mixtures

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open WilsonKernelInputResponse

/-- The variance of the actual log-score in the supplied positive context. -/
def contextScoreVariance (F w : C(ι→SU2,ℝ)) (a : ι→Frame) (c : ι→ℝ) : ℝ :=
  ProbabilityTheory.covariance (fun U=>deriv (fun t=>Real.log (F (rotation a c t U))) 0)
    (fun U=>deriv (fun t=>Real.log (F (rotation a c t U))) 0) (normalizedLaw volume (F*w))

/-- Generated-score centering is with respect to the actual reweighted law. -/
theorem generated_context_variance_le {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ)) (hQ : ∀x i,‖Q x i‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ)
    (w b : C(ι→SU2,ℝ)) (hw : ∀v,0<w v) (hb : LogDerivative a c w b) :
    contextScoreVariance (generatedWeight μ s Q W) w a c≤
      2*s*(∑i,c i^2)+covariance volume (generatedWeight μ s Q W*w) b b :=by
  have he (U : ι→SU2) : deriv (fun t=>Real.log (generatedWeight μ s Q W (rotation a c t U))) 0=
      generatedScore μ s Q W hW a c U:=
    (generatedScore_is_log_derivative μ s Q W hW a c U).deriv
  unfold contextScoreVariance
  simp_rw [he]
  rw [covariance_normalizedLaw volume _
    (fun v=>mul_pos (marginal_pos μ _ (jointDensity_pos s Q W hW) v) (hw v))]
  exact weighted_generated_variance_le μ hs Q hQ W hW a c w b hw hb

/-- Arbitrary actual histories have a fresh centered remainder bound. -/
theorem chain_context_variance_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (a : Link 4 n→Frame) (c : Link 4 n→ℝ)
    (w b : C(Field n,ℝ)) (_hw : ∀V,0<w V) (_hb : LogDerivative a c w b),
    contextScoreVariance (SU2WilsonAveragedChain.density n s (j+1) W) w a c≤
      2*s*(∑l,c l^2)+covariance volume (SU2WilsonAveragedChain.density n s (j+1) W*w) b b :=by
  intro j
  induction j with
  | zero=>
    intro W hW a c w b hw hb
    exact generated_context_variance_le volume hs (actualCenters n) (fun U l=>norm_mean_le U l)
      W hW a c w b hw hb
  | succ j ih=>
    intro W hW a c w b hw hb
    exact ih (coarseDensity (scaleIndex n (j+1)) s W) (coarseDensity_pos _ _ W hW) a c w b hw hb

/-- Both variances refer to the existing literal conditional law at fixed V. -/
theorem chain_conditional_variance_le {s : ℝ} (hs : 0≤s) (n j : ℕ)
    (W : C(Field (scaleIndex (doubleIndex n) (j+1)),ℝ)) (hW : ∀U,0<W U)
    (V : Field n) (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    let F:=SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W
    let S:=fun U=>deriv (fun t=>Real.log (F (rotation a c t U))) 0
    ProbabilityTheory.covariance S S (conditionalLaw n s F V)≤
      2*s*(∑l,c l^2)+ProbabilityTheory.covariance (inputScore n s V a c) (inputScore n s V a c)
        (conditionalLaw n s F V) :=by
  dsimp only
  let F:=SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W
  have h:=chain_context_variance_le hs (doubleIndex n) j W hW a c (rowWeight n s V) (inputScore n s V a c)
    (rowWeight_pos n s V) (fun t U=>hasDerivAt_rowWeight n s V a c U t)
  change contextScoreVariance F (rowWeight n s V) a c≤_ at h
  have hF:=SU2WilsonAveragedChain.density_pos (doubleIndex n) s (j+1) W hW
  rw [←covariance_normalizedLaw volume _
    (fun U=>mul_pos (hF U) (rowWeight_pos n s V U)) (inputScore n s V a c) (inputScore n s V a c)] at h
  exact h

/-- Thermal calibration is fresh at every nonempty depth; only the centered
next-kernel forcing remains on the right. -/
theorem wilson_fixed_retained_variance_thermal {β₀ β : ℝ} (hβ₀ : 0≤β₀) (hβ : β₀/2≤β)
    (n j : ℕ) (V : Field n) (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    let F:=SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
      (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    let S:=fun U=>deriv (fun t=>Real.log (F (rotation a c t U))) 0
    ProbabilityTheory.covariance S S (conditionalLaw n (4*β₀) F V)≤
      16*β*(∑l,c l^2)+ProbabilityTheory.covariance (inputScore n (4*β₀) V a c) (inputScore n (4*β₀) V a c)
        (conditionalLaw n (4*β₀) F V) :=by
  dsimp only
  have h:=chain_conditional_variance_le (s:=4*β₀) (by positivity) n j
    (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    (SU2WilsonAveragedBlock.wilsonDensity_pos _ _) V a c
  have hc : 2*(4*β₀)≤16*β:=by linarith only [hβ]
  have hm : 2*(4*β₀)*(∑l,c l^2)≤16*β*(∑l,c l^2):=
    mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _=>sq_nonneg _))
  linarith only [h,hm]

/-- Fisher information of the prior log density under its actual positive context. -/
def contextFisherInformation (F w : C(ι→SU2,ℝ)) (a : ι→Frame) (c : ι→ℝ) : ℝ :=
  (∫U : ι→SU2,(F U*w U)*(deriv (fun t=>Real.log (F (rotation a c t U))) 0)^2)/(∫U,F U*w U)

omit [DecidableEq ι] in
@[simp] lemma contextFisherInformation_one (F : C(ι→SU2,ℝ)) (a : ι→Frame) (c : ι→ℝ) :
    contextFisherInformation F 1 a c=fisherInformation F a c :=by
  simp only [contextFisherInformation,ContinuousMap.one_apply,mul_one,fisherInformation]

theorem actual_context_fisher_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (a : Link 4 n→Frame) (c : Link 4 n→ℝ)
    (w b : C(Field n,ℝ)) (hw : ∀V,0<w V) (hb : LogDerivative a c w b) :
    contextFisherInformation (coarseDensity n s W) w a c≤
      2*s*(∑l,c l^2)+expectation volume (coarseDensity n s W*w) (b^2) :=by
  have he (V : Field n) : deriv (fun t=>Real.log (coarseDensity n s W (rotation a c t V))) 0=
      generatedScore volume s (actualCenters n) W hW a c V:=
    (generatedScore_is_log_derivative volume s (actualCenters n) W hW a c V).deriv
  unfold contextFisherInformation
  simp_rw [he]
  exact weighted_generated_fisher_le volume hs (actualCenters n) (fun U l=>norm_mean_le U l) W hW a c w b hw hb

/-- An arbitrary finite generated prior has a fresh bound in every differentiable
positive context. The earlier input law remains unrestricted. -/
theorem chain_context_fisher_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (a : Link 4 n→Frame) (c : Link 4 n→ℝ)
    (w b : C(Field n,ℝ)) (_hw : ∀V,0<w V) (_hb : LogDerivative a c w b),
    contextFisherInformation (SU2WilsonAveragedChain.density n s (j+1) W) w a c≤
      2*s*(∑l,c l^2)+expectation volume (SU2WilsonAveragedChain.density n s (j+1) W*w) (b^2) :=by
  intro j
  induction j with
  | zero=>intro W hW a c w b hw hb;exact actual_context_fisher_le hs n W hW a c w b hw hb
  | succ j ih=>
    intro W hW a c w b hw hb
    exact ih (coarseDensity (scaleIndex n (j+1)) s W) (coarseDensity_pos _ _ W hW) a c w b hw hb

/-- The context is the actual next kernel at every fixed retained field. Its
input score is identified by an ordered-path derivative, not assumed. -/
theorem fixed_retained_chain_fisher_le {s : ℝ} (hs : 0≤s) (n j : ℕ)
    (W : C(Field (scaleIndex (doubleIndex n) (j+1)),ℝ)) (hW : ∀U,0<W U)
    (V : Field n) (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    contextFisherInformation (SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W)
      (rowWeight n s V) a c≤2*s*(∑l,c l^2)+
        expectation volume (SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W*rowWeight n s V)
          ((inputScore n s V a c)^2) :=
  chain_context_fisher_le hs (doubleIndex n) j W hW a c (rowWeight n s V) (inputScore n s V a c)
    (rowWeight_pos n s V) (fun t U=>hasDerivAt_rowWeight n s V a c U t)

/-- The same estimate as an integral under the existing literal conditional law. -/
theorem actual_conditional_fisher_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (W : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hW : ∀U,0<W U)
    (V : Field n) (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    let F:=coarseDensity (doubleIndex n) s W
    (∫U,(deriv (fun t=>Real.log (F (rotation a c t U))) 0)^2 ∂conditionalLaw n s F V)≤
      2*s*(∑l,c l^2)+∫U,(inputScore n s V a c U)^2 ∂conditionalLaw n s F V :=by
  let F:=coarseDensity (doubleIndex n) s W
  let B:=generatedScore volume s (actualCenters (doubleIndex n)) W hW a c
  have hF:=coarseDensity_pos (doubleIndex n) s W hW
  have hFw : ∀U,0<(F*rowWeight n s V) U:=fun U=>mul_pos (hF U) (rowWeight_pos n s V U)
  have he (U : Field (doubleIndex n)) : deriv (fun t=>Real.log (F (rotation a c t U))) 0=B U:=
    (generatedScore_is_log_derivative volume s (actualCenters (doubleIndex n)) W hW a c U).deriv
  have h:=actual_context_fisher_le hs (doubleIndex n) W hW a c (rowWeight n s V) (inputScore n s V a c)
    (rowWeight_pos n s V) (fun t U=>hasDerivAt_rowWeight n s V a c U t)
  change contextFisherInformation F (rowWeight n s V) a c≤_ at h
  unfold contextFisherInformation at h
  simp_rw [he] at h
  change (∫U,(deriv (fun t=>Real.log (F (rotation a c t U))) 0)^2 ∂conditionalLaw n s F V)≤_
  simp_rw [he]
  change (∫U,(B^2) U ∂normalizedLaw volume (F*rowWeight n s V))≤
    2*s*(∑l,c l^2)+∫U,((inputScore n s V a c)^2) U ∂normalizedLaw volume (F*rowWeight n s V)
  rw [integral_normalizedLaw volume _ hFw,integral_normalizedLaw volume _ hFw]
  exact h

/-- Every nonempty earlier chain satisfies the fixed-retained conditional bound. -/
theorem chain_conditional_fisher_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex (doubleIndex n) (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (V : Field n) (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ),
    let F:=SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W
    (∫U,(deriv (fun t=>Real.log (F (rotation a c t U))) 0)^2 ∂conditionalLaw n s F V)≤
      2*s*(∑l,c l^2)+∫U,(inputScore n s V a c U)^2 ∂conditionalLaw n s F V :=by
  intro j
  induction j with
  | zero=>intro W hW V a c;exact actual_conditional_fisher_le hs n W hW V a c
  | succ j ih=>
    intro W hW V a c
    exact ih (coarseDensity (scaleIndex (doubleIndex n) (j+1)) s W) (coarseDensity_pos _ _ W hW) V a c

/-- For the Wilson starting family the fresh term is at most sixteen times
beta times source mass, before volume, finite depth and retained fields.
The next-kernel forcing expectation is still an explicit obligation. -/
theorem wilson_fixed_retained_fisher_thermal {β₀ β : ℝ} (hβ₀ : 0≤β₀) (hβ : β₀/2≤β)
    (n j : ℕ) (V : Field n) (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) :
    let F:=SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
      (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    (∫U,(deriv (fun t=>Real.log (F (rotation a c t U))) 0)^2 ∂conditionalLaw n (4*β₀) F V)≤
      16*β*(∑l,c l^2)+∫U,(inputScore n (4*β₀) V a c U)^2 ∂conditionalLaw n (4*β₀) F V :=by
  dsimp only
  have h:=chain_conditional_fisher_le (s:=4*β₀) (by positivity) n j
    (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    (SU2WilsonAveragedBlock.wilsonDensity_pos _ _) V a c
  have hc : 2*(4*β₀)≤16*β:=by linarith only [hβ]
  have hm : 2*(4*β₀)*(∑l,c l^2)≤16*β*(∑l,c l^2):=
    mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _=>sq_nonneg _))
  linarith only [h,hm]

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalFisher
