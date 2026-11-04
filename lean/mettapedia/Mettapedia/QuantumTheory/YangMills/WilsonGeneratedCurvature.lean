import Mettapedia.QuantumTheory.YangMills.WilsonRootedFisher

/-!
# Pointwise curvature of actual generated Wilson densities

The last normalized kernel gives an exact contact-minus-posterior-variance
formula at each fixed output field. In particular the negative log density
has directional curvature at most `s * sum c^2`, independently of the input
density, volume and preceding depth. This is an upper bound; the posterior
variance remains essential for any positive lower reserve.

The rooted versions hold exterior roots fixed and differentiate selected
group rotations. They concern the generated prior density relative to Haar;
they do not include the next kernel or a logarithmic-coordinate Jacobian.
Consequently neither a lower conditional reserve nor a spatial row estimate
is asserted. With `s=4*beta_start` and `beta>=beta_start/2`, the actual Wilson
chain has upper bound `8*beta*sum c^2` before volume, depth and background.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedCurvature
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonBlockElimination WilsonGeneratedFisher
open WilsonConditionalFisher

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma rotation_add (a : ι→Frame) (c : ι→ℝ) (t u : ℝ) (v : ι→SU2) :
    rotation a c (t+u) v=rotation a c t (rotation a c u v) :=by
  funext i
  simp only [rotation,mul_add,flow_add,mul_assoc]

section Mixtures
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private lemma ci {f : X→ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma generatedScore_derivative (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ))
    (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) :
    HasDerivAt (fun t=>generatedScore μ s Q W hW a c (rotation a c t v))
      (posteriorVariance μ s Q W hW a c v-
        project μ (jointDensity s Q W) (jointDensity_pos s Q W hW) (completeContact s Q c) v) 0 :=by
  let f (t : ℝ) (x : X):=W x*productDensity s (Q x) (rotation a c t v)
  let r (t : ℝ) (x : X):=f t x*productScore s (Q x) a c (rotation a c t v)
  let z (t : ℝ) (x : X):=f t x*((productScore s (Q x) a c (rotation a c t v))^2-
    productContact s (Q x) c (rotation a c t v))
  have hv : Continuous (fun p : ℝ×X=>(p.1,v)):=continuous_fst.prodMk continuous_const
  have hrot : Continuous (fun p : ℝ×X=>rotation a c p.1 v):=by
    convert! (continuous_rotation a c).comp hv using 1
  have hc : Continuous (fun p : ℝ×X=>(Q p.2,rotation a c p.1 v)):=
    (Q.continuous.comp continuous_snd).prodMk hrot
  have hD:=(continuous_productDensity (ι:=ι) s).comp hc
  have hS:=(continuous_productScore s a c).comp hc
  have hC:=(continuous_productContact s c).comp hc
  have hf : Continuous f.uncurry:=by
    convert! (W.continuous.comp (continuous_snd : Continuous (fun p : ℝ×X=>p.2))).mul hD using 1
  have hr : Continuous r.uncurry:=by convert! hf.mul hS using 1
  have hz : Continuous z.uncurry:=by convert! hf.mul ((hS.pow 2).sub hC) using 1
  have hd (t : ℝ) (x : X) : HasDerivAt (fun u=>f u x) (r t x) t :=by
    convert! (hasDerivAt_productDensity s (Q x) a c v t).const_mul (W x) using 1
    dsimp only [r,f];ring
  have hd' (t : ℝ) (x : X) : HasDerivAt (fun u=>r u x) (z t x) t :=by
    convert! (hd t x).mul (hasDerivAt_productScore s (Q x) a c v t) using 1
    dsimp only [z,r];ring
  have h0:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ f r hf hr hd 0
  have h1:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ r z hr hz hd' 0
  have hp : 0<∫x,f 0 x ∂μ:=by
    have hp:=WilsonKernelTransport.generated_pos μ volume (outputKernel s Q) W hW v
    change 0<∫x,W x*productDensity s (Q x) v ∂μ at hp
    simpa only [f,rotation_zero] using hp
  have hf0 : Continuous (fun x=>f 0 x):=by
    have h : Continuous (fun x : X=>((0:ℝ),x)):=continuous_const.prodMk continuous_id
    convert! hf.comp h using 1
  have hqv : Continuous (fun x : X=>(Q x,v)):=Q.continuous.prodMk continuous_const
  have hss : Continuous (fun x=>productScore s (Q x) a c v):=by
    convert! (continuous_productScore s a c).comp hqv using 1
  have hcs : Continuous (fun x=>productContact s (Q x) c v):=by
    convert! (continuous_productContact s c).comp hqv using 1
  have hs2 : Integrable (fun x=>f 0 x*(productScore s (Q x) a c v)^2) μ:=
    ci μ (hf0.mul (hss.pow 2))
  have hcc : Integrable (fun x=>f 0 x*productContact s (Q x) c v) μ:=ci μ (hf0.mul hcs)
  have he : (∫x,z 0 x ∂μ)=
      (∫x,f 0 x*(productScore s (Q x) a c v)^2 ∂μ)-
      ∫x,f 0 x*productContact s (Q x) c v ∂μ :=by
    simp only [z,rotation_zero,mul_sub]
    exact integral_sub hs2 hcc
  convert! h1.div h0 hp.ne' using 1
  change _=((∫x,z 0 x ∂μ)*(∫x,f 0 x ∂μ)-
    (∫x,r 0 x ∂μ)*(∫x,r 0 x ∂μ))/(∫x,f 0 x ∂μ)^2
  rw [he]
  simp only [posteriorVariance,fiberCovariance,project,marginal,completeScore,completeContact,
    jointDensity,WilsonKernelTransport.joint,outputKernel,ContinuousMap.coe_mk,
    CompactTransferGap.ProductMeasure.partialIntegral,WilsonKernelTransport.fineMark,
    ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply]
  simp only [f,r,rotation_zero,pow_two] at hp ⊢
  field_simp
  <;> ring

lemma generated_log_derivative (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ))
    (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) (t : ℝ) :
    HasDerivAt (fun u=>Real.log (generatedWeight μ s Q W (rotation a c u v)))
      (generatedScore μ s Q W hW a c (rotation a c t v)) t :=by
  have h0 : HasDerivAt (fun u=>Real.log (generatedWeight μ s Q W (rotation a c u (rotation a c t v))))
      (generatedScore μ s Q W hW a c (rotation a c t v)) (t-t):=by
    simpa only [sub_self] using generatedScore_is_log_derivative μ s Q W hW a c (rotation a c t v)
  have h:=h0.comp (h:=fun u : ℝ=>u-t) t
    ((hasDerivAt_id t).sub_const t)
  have he (u : ℝ) : rotation a c (u-t) (rotation a c t v)=rotation a c u v :=by
    rw [←rotation_add,sub_add_cancel]
  simpa only [Function.comp_def,sub_self,one_mul,mul_one,he] using h

/-- The fixed output is differentiated while the actual input is integrated.
All latent correlations are retained in the posterior variance. -/
theorem generated_curvature_identity (s : ℝ) (Q : C(X,ι→ℍ)) (W : C(X,ℝ))
    (hW : ∀x,0<W x) (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) :
    deriv (deriv (fun t=>-Real.log (generatedWeight μ s Q W (rotation a c t v)))) 0=
      project μ (jointDensity s Q W) (jointDensity_pos s Q W hW) (completeContact s Q c) v-
      posteriorVariance μ s Q W hW a c v :=by
  have hd : deriv (fun t=>-Real.log (generatedWeight μ s Q W (rotation a c t v)))=
      fun t=>-generatedScore μ s Q W hW a c (rotation a c t v):=by
    funext t;exact (generated_log_derivative μ s Q W hW a c v t).neg.deriv
  rw [hd]
  convert! (generatedScore_derivative μ s Q W hW a c v).neg.deriv using 1
  ring

/-- Sharp one-sided curvature control. No lower curvature bound is inferred. -/
theorem generated_curvature_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ))
    (hQ : ∀x i,‖Q x i‖≤1) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (a : ι→Frame) (c : ι→ℝ) (v : ι→SU2) :
    deriv (deriv (fun t=>-Real.log (generatedWeight μ s Q W (rotation a c t v)))) 0≤s*∑i,c i^2 :=by
  rw [generated_curvature_identity μ s Q W hW]
  have hn:=posteriorVariance_nonneg μ s Q W hW a c v
  have hb:=expectation_mono μ ((jointDensity s Q W).curry v)
    ((completeContact s Q c).curry v) (ContinuousMap.const X (s*∑i,c i^2) * (1 : C(X,ℝ)))
    (fun x=>jointDensity_pos s Q W hW (v,x)) (fun x=>by
      simp only [completeContact,ContinuousMap.curry_apply,ContinuousMap.coe_mk,
        ContinuousMap.const_apply,mul_one]
      change s*(∑i,c i^2*pairing (v i) (Q x i))≤s*∑i,c i^2
      apply mul_le_mul_of_nonneg_left _ hs
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (sq_nonneg _) ((abs_le.mp ((abs_pairing_le _ _).trans (hQ x i))).2))
  rw [expectation_const_mul,expectation_one μ _ (fun x=>jointDensity_pos s Q W hW (v,x)),mul_one] at hb
  change project μ (jointDensity s Q W) (jointDensity_pos s Q W hW) (completeContact s Q c) v≤_ at hb
  linarith only [hn,hb]

end Mixtures

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths

theorem actual_generated_curvature_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U)
    (a : Link 4 n→Frame) (c : Link 4 n→ℝ) (V : Field n) :
    deriv (deriv (fun t=>-Real.log (coarseDensity n s W (rotation a c t V)))) 0≤s*∑l,c l^2 :=
  generated_curvature_le volume hs (actualCenters n) (fun U l=>norm_mean_le U l) W hW a c V

/-- The constant is set before volume, actual preceding depth, input law and output field. -/
theorem chain_curvature_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (a : Link 4 n→Frame) (c : Link 4 n→ℝ) (V : Field n),
    deriv (deriv (fun t=>-Real.log (SU2WilsonAveragedChain.density n s (j+1) W
      (rotation a c t V)))) 0≤s*∑l,c l^2 :=by
  intro j
  induction j with
  | zero=>intro W hW a c V;exact actual_generated_curvature_le hs n W hW a c V
  | succ j ih=>
    intro W hW a c V
    exact ih (coarseDensity (scaleIndex n (j+1)) s W) (coarseDensity_pos _ _ W hW) a c V

theorem wilson_chain_curvature_thermal {β₀ β : ℝ} (hβ₀ : 0≤β₀) (hβ : β₀/2≤β)
    (n j : ℕ) (a : Link 4 n→Frame) (c : Link 4 n→ℝ) (V : Field n) :
    deriv (deriv (fun t=>-Real.log (SU2WilsonAveragedChain.density n (4*β₀) (j+1)
      (wilsonDensity (scaleIndex n j) β₀) (rotation a c t V)))) 0≤8*β*∑l,c l^2 :=by
  exact (chain_curvature_le (s:=4*β₀) (by positivity) n j
    (wilsonDensity (scaleIndex n j) β₀) (wilsonDensity_pos _ _) a c V).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hβ]) (sum_nonneg (fun _ _=>sq_nonneg _)))

open WilsonRootedFisher SU2WilsonAveragedRooted

section RootMixtures
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Fixed exterior factors stay in the hidden law. The displayed selected
coordinates are parameters, not variables of the posterior integral. -/
theorem restricted_curvature_le {s : ℝ} (hs : 0≤s) (Q : C(X,ι→ℍ))
    (hQ : ∀x i,‖Q x i‖≤1) (W : C(X,ℝ)) (hW : ∀x,0<W x)
    (P : ι→Prop) [DecidablePred P] (v : ι→SU2)
    (a : {i // P i}→Frame) (c : {i // P i}→ℝ) (u : {i // P i}→SU2) :
    deriv (deriv (fun t=>-Real.log (generatedWeight μ s Q W (patch P v (rotation a c t u))))) 0≤
      s*∑i,c i^2 :=by
  have he (z : {i // P i}→SU2) : generatedWeight μ s Q W (patch P v z)=
      generatedWeight μ s (restrictedCenters Q P) (frozenWeight s Q W P v) z:=
    congrArg (fun F : C({i // P i}→SU2,ℝ)=>F z) (generatedWeight_patch μ s Q W P v)
  simp_rw [he]
  exact generated_curvature_le μ hs (restrictedCenters Q P) (fun x i=>hQ x i)
    (frozenWeight s Q W P v) (frozenWeight_pos s Q W hW P v) a c u

theorem rooted_restricted_curvature_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (Q : C(X,Link 4 (doubleIndex n)→ℍ)) (hQ : ∀x l,‖Q x l‖≤1)
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (V : Field n)
    (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : {i // P i}→Frame) (c : {i // P i}→ℝ) (u : {i // P i}→SU2) :
    deriv (deriv (fun t=>-Real.log (generatedWeight μ s Q W
      (rootedSection n V (patch P v (rotation a c t u)))))) 0≤s*∑i,c i^2 :=by
  have he (z : RootConfig n) : generatedWeight μ s Q W (rootedSection n V z)=
      generatedWeight μ s (rootedCentersMap n V Q) (rootedInputWeight n s Q W) z:=
    congrArg (fun F : C(RootConfig n,ℝ)=>F z) (generatedWeight_rootedSection μ n s Q W V)
  simp_rw [he]
  exact restricted_curvature_le μ hs (rootedCentersMap n V Q)
    (fun x i=>(norm_rootedCenters n V (Q x) i).trans_le (hQ x (freeLink n i)))
    (rootedInputWeight n s Q W) (rootedInputWeight_pos n s Q W hW) P v a c u

end RootMixtures

theorem actual_rooted_restricted_curvature_le {s : ℝ} (hs : 0≤s) (n : ℕ)
    (W : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hW : ∀U,0<W U) (V : Field n)
    (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : {i // P i}→Frame) (c : {i // P i}→ℝ) (u : {i // P i}→SU2) :
    deriv (deriv (fun t=>-Real.log (coarseDensity (doubleIndex n) s W
      (rootedSection n V (patch P v (rotation a c t u)))))) 0≤s*∑i,c i^2 :=
  rooted_restricted_curvature_le volume hs n (actualCenters (doubleIndex n))
    (fun U l=>norm_mean_le U l) W hW V P v a c u

theorem chain_rooted_restricted_curvature_le {s : ℝ} (hs : 0≤s) (n : ℕ) : ∀j
    (W : C(Field (scaleIndex (doubleIndex n) (j+1)),ℝ)) (_hW : ∀U,0<W U)
    (V : Field n) (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : {i // P i}→Frame) (c : {i // P i}→ℝ) (u : {i // P i}→SU2),
    deriv (deriv (fun t=>-Real.log (SU2WilsonAveragedChain.density (doubleIndex n) s (j+1) W
      (rootedSection n V (patch P v (rotation a c t u)))))) 0≤s*∑i,c i^2 :=by
  intro j
  induction j with
  | zero=>intro W hW V P hP v a c u;exact actual_rooted_restricted_curvature_le hs n W hW V P v a c u
  | succ j ih=>
    intro W hW V P hP v a c u
    exact ih (coarseDensity (scaleIndex (doubleIndex n) (j+1)) s W)
      (coarseDensity_pos _ _ W hW) V P v a c u

theorem wilson_rooted_restricted_curvature_thermal {β₀ β : ℝ} (hβ₀ : 0≤β₀) (hβ : β₀/2≤β)
    (n j : ℕ) (V : Field n) (P : RootIndex n→Prop) [DecidablePred P] (v : RootConfig n)
    (a : {i // P i}→Frame) (c : {i // P i}→ℝ) (u : {i // P i}→SU2) :
    deriv (deriv (fun t=>-Real.log (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
      (wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
      (rootedSection n V (patch P v (rotation a c t u)))))) 0≤8*β*∑i,c i^2 :=by
  exact (chain_rooted_restricted_curvature_le (s:=4*β₀) (by positivity) n j
    (wilsonDensity (scaleIndex (doubleIndex n) j) β₀) (wilsonDensity_pos _ _) V P v a c u).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hβ]) (sum_nonneg (fun _ _=>sq_nonneg _)))

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedCurvature
