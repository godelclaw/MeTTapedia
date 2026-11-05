/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularKinetic
import Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedHistoryHessian

/-!
# The next root law from the actual regular Wilson output

The first fixed regular-chart output ratio is the prior for the next
integration. Multiplying it by the actual normalized averaged kernel gives
an explicit positive continuous weight on the next free root variables,
with the tree links held fixed. Its full root-Haar normalizer is positive.
The logarithmic-coordinate density retains the exact Haar Jacobian, and
its normalized integral over the exponential chart equals one.

At the aligned root reference, the next kernel contributes exactly its
positive block-derivative square plus the finite-parameter radial
normalizer contact. This identity holds at every retained background.
The Haar logarithmic density contributes (2/3)*sum_i norm(X_i)^2.
The prior is never replaced by another Wilson action.

At every flat retained background, including nontrivial flat holonomy,
the previous generated kinetic/winding lower bound and the next kernel
give a conditional reserve. Put gamma=1/(589896*pi^2). For next parameter
s=delta*beta, delta>=4, the genuine normalized density has second
negative-log derivative at the aligned reference at least

  (2*gamma*beta+2/3)*sum_i norm(X_i)^2.

All inherited Chart hypotheses remain. The thermal cutoff is p/sqrt(beta),
the radius and exterior are at most cutoff<=1, and
beta >= (K(p)*V4(eta/4)/(2*gamma))^2. The constants precede volume,
flat background, region and admissible exterior. Primitive first-input
chart-integral agreement still requires radius and exterior<=cutoff/2.

This is a pointwise Hessian estimate at zero, not convexity throughout
the next chart. The first prior still comes from a fixed regular chart;
its gauge invariance is not assumed or proved. The root-Haar identity is
not a gauge reduction of the full torus law. Covariant chart assembly,
curved-background comparison, selected-root marginalization, bad-field
interfaces and full-Haar reconstruction remain necessary for iteration.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion ContDiff Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularCurrent
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonBlockPilot SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedNormalizer
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedLaplace SU2WilsonAveragedHaarHistory
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonRegularKinetic WilsonKernelOutputResponse WilsonGeneratedFisher WilsonConditionalCenter
open WilsonFlatKineticElimination WilsonFlatKineticComparison WilsonFlatGaussianSources
open SU2WilsonAveragedNormalizerHessian WilsonDyadicGeometry WilsonCurrentWard
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHaarQuadratic
open WilsonBlockGauge
open Mettapedia.Analysis
open Mettapedia.ProbabilityTheory.LogConcave

/-- The actual first regular output prior, on the lattice of the next input. -/
def prior (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) : C(Field (doubleIndex n),ℝ) :=
  hn ▸ outputRatio R

private lemma cast_positive {n m : ℕ} (h : n=m) (F : C(Field n,ℝ))
    (hF : ∀U,0<F U) (U : Field m) : 0<(h ▸ F) U := by
  subst m
  exact hF U

private lemma cast_apply {n m : ℕ} (h : n=m) (F : C(Field n,ℝ))
    (U : Field m) : (h ▸ F) U=F (h.symm ▸ U) := by
  subst m
  rfl

private lemma coarseRay_cast {n m : ℕ} (h : n=m) (V : Field n)
    (B : Link 4 m→Vector) (t : ℝ) :
    WilsonHaarSchurResponse.coarseRay n V (h.symm ▸ B) t=
      h.symm ▸ WilsonHaarSchurResponse.coarseRay m (h ▸ V) B t := by
  subst m
  rfl

lemma prior_pos (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (U : Field (doubleIndex n)) : 0<prior R hn U :=
  cast_positive hn (outputRatio R) (outputRatio_pos R) U

lemma prior_ray (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (V : Field n)
    (hbase : hn ▸ R.retained=referenceLift V) (X : Tangent n) (t : ℝ) :
    prior R hn (rootedChart n V (t • X))=
      outputRatio R (WilsonHaarSchurResponse.coarseRay R.n R.retained
        (hn.symm ▸ rootVectorL n X) t) := by
  rw [prior,cast_apply,coarseRay_cast hn,hbase]
  have he : rootedChart n V (t • X)=
      WilsonHaarSchurResponse.coarseRay (doubleIndex n) (referenceLift V) (rootVectorL n X) t := by
    change rootedChart n V (t • X)=leftVariation (referenceLift V)
      (fun e=>imaginary (vectorL (rootJet n X e))) t
    rw [imaginary_rootJet,rootVariation_eq]
  rw [he]

lemma kernelRay_decomposition (n : ℕ) (s : ℝ) (V : Field n) (X : Tangent n) (t : ℝ) :
    (∑l,relativeKernelCost s (mean (rootedChart n V (t • X)) l) (V l))=
      s*softPenalty V (rootedChart n V (t • X))+
        WilsonHaarSchurResponse.normalizerRay n 0 s V X t := by
  simp_rw [relativeKernelCost_eq]
  rw [sum_add_distrib,←mul_sum]
  rfl

lemma meanRay_derivative (n : ℕ) (V : Field n) (X : Tangent n) (l : Link 4 n) :
    HasDerivAt (fun t : ℝ=>mean (rootedChart n V (t • X)) l)
      ((fderiv ℝ (fun A : Tangent n=>mean (rootedChart n V A) l) 0) X) 0 := by
  have hc := ((contDiff_mean_rootedChart n V l).differentiable (by simp)).differentiableAt (x:=0) |>.hasFDerivAt
  have hc' : HasFDerivAt (fun A : Tangent n=>mean (rootedChart n V A) l)
      (fderiv ℝ (fun A : Tangent n=>mean (rootedChart n V A) l) 0) ((fun t : ℝ=>t • X) 0) := by
    simpa only [zero_smul] using hc
  simpa only [Function.comp_def,id_eq,one_smul] using
    hc'.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).smul_const X)

lemma softRay_regular (n : ℕ) (V : Field n) (X : Tangent n) :
    ContDiffAt ℝ 2 (fun t : ℝ=>softPenalty V (rootedChart n V (t • X))) 0 :=
  contDiffAt_historyPenalty_of_alignedCurve n 0 (fun _=>V)
    (fixedRay n 0 V X) (fun _=>contDiff_const) (aligned_fixedRay n 0 V X)

/-- The next actual kernel tangent at an aligned root is valid at every background. -/
lemma softRay_second (n : ℕ) (V : Field n) (X : Tangent n) :
    deriv (deriv (fun t : ℝ=>softPenalty V (rootedChart n V (t • X)))) 0=
      countingMass (rootBlockL n V X) := by
  have h := (historyPenalty_hessian_of_alignedCurve n 0 (fun _=>V)
    (fixedRay n 0 V X) (fun _=>contDiff_const) (aligned_fixedRay n 0 V X)).deriv
  change deriv (deriv (fun t : ℝ=>softPenalty V (rootedChart n V (t • X)))) 0=
    ∑l,‖deriv (fun _ : ℝ=>quaternion (V l)) 0-
      deriv (fun t : ℝ=>mean (rootedChart n V (t • X)) l) 0‖^2 at h
  rw [h]
  simp only [deriv_const,zero_sub,norm_neg,countingMass,rootBlockL,
    LinearMap.coe_mk,AddHom.coe_mk,norm_mul,norm_star,norm_quaternion,mul_one]
  apply sum_congr rfl
  intro l _
  rw [(meanRay_derivative n V X l).deriv]

lemma kernelRay_regular (n : ℕ) (s : ℝ) (V : Field n) (X : Tangent n) :
    ContDiffAt ℝ 2 (fun t : ℝ=>∑l,relativeKernelCost s
      (mean (rootedChart n V (t • X)) l) (V l)) 0 := by
  have he := funext (kernelRay_decomposition n s V X)
  rw [he]
  exact (contDiffAt_const.mul (softRay_regular n V X)).add
    (WilsonHaarSchurResponse.normalizerRay_regular n 0 s V X)

lemma kernelRay_second (n : ℕ) (s : ℝ) (V : Field n) (X : Tangent n) :
    deriv (deriv (fun t : ℝ=>∑l,relativeKernelCost s
      (mean (rootedChart n V (t • X)) l) (V l))) 0=
      s*countingMass (rootBlockL n V X)+
        WilsonCurvedHistoryHessian.normalizerContact n 0 s V X := by
  rw [funext (kernelRay_decomposition n s V X),deriv_deriv_add_of_contDiffAt
    (contDiffAt_const.mul (softRay_regular n V X))
    (WilsonHaarSchurResponse.normalizerRay_regular n 0 s V X),deriv2_const_mul,softRay_second]
  rfl

lemma kernelRay_second_lower (n : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n) (X : Tangent n) :
    s*countingMass (rootBlockL n V X)≤
      deriv (deriv (fun t : ℝ=>∑l,relativeKernelCost s
        (mean (rootedChart n V (t • X)) l) (V l))) 0 := by
  rw [kernelRay_second]
  exact le_add_of_nonneg_right (WilsonCurvedHistoryHessian.normalizerContact_nonneg n 0 hs V X)


private lemma action_cast {n m : ℕ} (h : n=m) (V : Field n) :
    SU2WilsonAssembly.ScaleTwo.totalAction m (h ▸ V)=
      SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  subst m
  rfl

private lemma integer_cast {n m : ℕ} (h : n=m) (V : Field n) (B : Link 4 m→Vector) :
    WilsonKineticWinding.integerQuadratic 0 V (h.symm ▸ B)=
      WilsonKineticWinding.integerQuadratic 0 (h ▸ V) B := by
  subst m
  rfl

private lemma mass_cast {n m : ℕ} (h : n=m) (B : Link 4 m→Vector) :
    (∑l : Link 4 n,‖(h.symm ▸ B) l‖^2)=∑l : Link 4 m,‖B l‖^2 := by
  subst m
  rfl

lemma prior_second_lower (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (V : Field n)
    (hbase : hn ▸ R.retained=referenceLift V)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β) (X : Tangent n) :
    2*R.β*generatedQuadratic (doubleIndex n) 0 4 (referenceLift V) (rootVectorL n X)-
      ε*R.β*SU2HaarLaplace.coordinateMass X≤
        deriv (deriv (fun t : ℝ=>-Real.log (prior R hn (rootedChart n V (t • X))))) 0 := by
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0 := by
    rw [←action_cast hn R.retained,hbase,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hflat,mul_zero]
  have hh := output_curvature_ge_kinetic_winding_tangent R hf hthermal hr1 hR hb hε hβ
    (hn.symm ▸ rootVectorL n X)
  rw [integer_cast hn,hbase,mass_cast hn,rootVectorL_mass,
    WilsonKineticWinding.integerQuadratic_eq_generated 0 (referenceLift V)
      (referenceFamily_flat n V hflat 1)] at hh
  simp_rw [prior_ray R hn V hbase X]
  nlinarith only [hh]

local instance space_nonempty (R : Chart) : Nonempty (WilsonRegularOutput.Space R) :=
  ⟨fun _=>⟨0,by simpa only [Metric.mem_closedBall,dist_self] using R.radius_pos.le⟩⟩
local instance output_probability (R : Chart) : IsProbabilityMeasure (oneProfile R).system.law :=
  (oneProfile R).system.probability

lemma logOutput_regular (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    Differentiable ℝ (fun t : ℝ=>-Real.log (outputRatio R (rotation a c t R.retained))) ∧
      DifferentiableAt ℝ (deriv (fun t : ℝ=>-Real.log (outputRatio R
        (rotation a c t R.retained)))) 0 := by
  have h (t : ℝ) := (WilsonGeneratedCurvature.generated_log_derivative (X:=WilsonRegularOutput.Space R)
    (oneProfile R).system.law (R.α*R.β) (centers R) (counterweight R)
      (counterweight_pos R) a c R.retained t).neg
  have he : deriv (fun t : ℝ=>-Real.log (outputRatio R (rotation a c t R.retained)))=
      (fun t : ℝ=>-generatedScore (oneProfile R).system.law (R.α*R.β) (centers R)
        (counterweight R) (counterweight_pos R) a c (rotation a c t R.retained)) :=
    funext (fun t : ℝ=>(h t).deriv)
  refine ⟨fun t : ℝ=>(h t).differentiableAt,?_⟩
  rw [he]
  exact (WilsonGeneratedCurvature.generatedScore_derivative (X:=WilsonRegularOutput.Space R)
    (oneProfile R).system.law (R.α*R.β) (centers R) (counterweight R)
      (counterweight_pos R) a c R.retained).neg.differentiableAt

lemma priorRay_regular (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (V : Field n)
    (hbase : hn ▸ R.retained=referenceLift V) (X : Tangent n) :
    Differentiable ℝ (fun t : ℝ=>-Real.log (prior R hn (rootedChart n V (t • X)))) ∧
      DifferentiableAt ℝ (deriv (fun t : ℝ=>-Real.log (prior R hn
        (rootedChart n V (t • X))))) 0 := by
  obtain ⟨a,ha⟩ := exists_outputTangent R (hn.symm ▸ rootVectorL n X)
  have h := logOutput_regular R a (fun l=>‖(hn.symm ▸ rootVectorL n X) l‖)
  simp only [rotation_eq_coarseRay,ha] at h
  simpa only [prior_ray R hn V hbase X] using h

private lemma second_add {f g : ℝ→ℝ} (hf : Differentiable ℝ f)
    (hdf : DifferentiableAt ℝ (deriv f) 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun t : ℝ=>f t+g t)) 0=deriv (deriv f) 0+deriv (deriv g) 0 := by
  have he : deriv (fun t : ℝ=>f t+g t)=ᶠ[𝓝 (0:ℝ)] (fun t : ℝ=>deriv f t+deriv g t) := by
    filter_upwards [hg.eventually (by norm_num)] with t ht
    exact ((hf t).hasDerivAt.add (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [he.deriv_eq]
  exact (hdf.hasDerivAt.add ((hg.derivWithin (m:=1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt).deriv

/-- Exact next rooted conditional action with the regular generated prior. -/
def hamiltonian (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (X : Tangent n) : ℝ :=
  -Real.log (prior R hn (rootedChart n V X))+
    ((∑l,relativeKernelCost s (mean (rootedChart n V X) l) (V l))+
      ∑i,haarPotential (X i))

lemma hamiltonian_second (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V) (X : Tangent n) :
    deriv (deriv (fun t : ℝ=>hamiltonian R hn s V (t • X))) 0=
      deriv (deriv (fun t : ℝ=>-Real.log (prior R hn (rootedChart n V (t • X))))) 0+
        s*countingMass (rootBlockL n V X)+
        WilsonCurvedHistoryHessian.normalizerContact n 0 s V X+
          (2/3:ℝ)*SU2HaarLaplace.coordinateMass X := by
  have hp := priorRay_regular R hn V hbase X
  have hh : ContDiffAt ℝ 2 (fun t : ℝ=>∑i,haarPotential (t • X i)) 0 :=
    ContDiffAt.sum (fun i _=>contDiffAt_haarPotential_line (X i))
  unfold hamiltonian
  simp only [Pi.smul_apply]
  rw [second_add hp.1 hp.2 ((kernelRay_regular n s V X).add hh),
    deriv_deriv_add_of_contDiffAt (kernelRay_regular n s V X) hh,
    kernelRay_second,selectedHaar_ray_second]
  change _=_+_+_+(2/3:ℝ)*(∑i,‖X i‖^2)
  ring


/-- The next root-coordinate density, with its regular prior and exact Haar factor. -/
def chartDensity (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (X : Tangent n) : ℝ :=
  productJacobian X*prior R hn (rootedChart n V X)*
    SU2WilsonAveragedBlock.density n s (V,rootedChart n V X)

lemma chartDensity_pos (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) {X : Tangent n} (hX : X∈logDomain (RootIndex n)) :
    0<chartDensity R hn s V X :=
  mul_pos (mul_pos (productJacobian_pos hX) (prior_pos R hn _))
    (SU2WilsonAveragedBlock.density_pos n s _)

lemma hamiltonian_log_density (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) {X : Tangent n} (hX : X∈logDomain (RootIndex n)) :
    hamiltonian R hn s V X= -Real.log (chartDensity R hn s V X)+
      (Fintype.card (Link 4 n):ℝ)*Real.log (SU2WilsonAveragedKernel.rho s (1:ℍ) 1) := by
  have hj : (∑i,haarPotential (X i))= -Real.log (productJacobian X) := by
    rw [log_productJacobian hX]
    simp only [haarPotential,sum_neg_distrib]
  rw [hamiltonian,sum_relativeKernelCost_eq_log_density,hj,chartDensity,
    Real.log_mul (mul_ne_zero (productJacobian_pos hX).ne' (prior_pos R hn _).ne')
      (SU2WilsonAveragedBlock.density_pos n s _).ne',
    Real.log_mul (productJacobian_pos hX).ne' (prior_pos R hn _).ne']
  ring

lemma exp_neg_hamiltonian (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) {X : Tangent n} (hX : X∈logDomain (RootIndex n)) :
    Real.exp (-hamiltonian R hn s V X)=chartDensity R hn s V X*
      Real.exp (-(Fintype.card (Link 4 n):ℝ)*Real.log (SU2WilsonAveragedKernel.rho s (1:ℍ) 1)) := by
  rw [hamiltonian_log_density R hn s V hX,neg_add,neg_neg,Real.exp_add,
    Real.exp_log (chartDensity_pos R hn s V hX)]
  congr 2
  ring

theorem hamiltonian_second_lower (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {δ : ℝ} (hδ : 4≤δ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β) (X : Tangent n) :
    ((4*SU2WilsonAveragedStiffness.uniformConditionalRate 4-ε)*R.β+2/3)*
      SU2HaarLaplace.coordinateMass X≤
        deriv (deriv (fun t : ℝ=>hamiltonian R hn (δ*R.β) V (t • X))) 0 := by
  have hp := prior_second_lower R hn V hbase hflat hthermal hr1 hR hb hε hβ X
  have hc := mul_le_mul_of_nonneg_left
    (generated_conditional_coercivity (by norm_num : (4:ℝ)≤4) hδ n 0 V hflat X)
      (show 0≤R.β by linarith [R.coupling])
  have hnrm := WilsonCurvedHistoryHessian.normalizerContact_nonneg n 0
    (show 0≤δ*R.β by nlinarith [R.coupling]) V X
  rw [hamiltonian_second R hn (δ*R.β) V hbase X]
  change _≤_+_+_+(2/3:ℝ)*SU2HaarLaplace.coordinateMass X
  change _≤R.β*(2*generatedQuadratic (doubleIndex n) 0 4 (referenceLift V)
    (rootVectorL n X)+δ*countingMass (rootBlockL n V X)) at hc
  nlinarith only [hp,hc,hnrm]


/-- A positive flat conditional reserve with its rate fixed before volume. -/
theorem hamiltonian_flat_reserve (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {δ : ℝ} (hδ : 4≤δ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/
        (2*SU2WilsonAveragedStiffness.uniformConditionalRate 4))^2≤R.β) (X : Tangent n) :
    (2*SU2WilsonAveragedStiffness.uniformConditionalRate 4*R.β+2/3)*
      SU2HaarLaplace.coordinateMass X≤
        deriv (deriv (fun t : ℝ=>hamiltonian R hn (δ*R.β) V (t • X))) 0 := by
  have h := hamiltonian_second_lower R hn hδ V hbase hflat hthermal hr1 hR hb
    (show 0<2*SU2WilsonAveragedStiffness.uniformConditionalRate 4 from
      mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))) hβ X
  convert h using 1
  ring

/-- Prior times the actual next kernel, with the tree links held fixed. -/
def rootWeight (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) : C(RootConfig n,ℝ) :=
  ⟨fun u=>prior R hn (rootedSection n V u)*
    SU2WilsonAveragedBlock.density n s (V,rootedSection n V u),by
      exact ((prior R hn).continuous.comp (continuous_rootedSection n V)).mul
        ((SU2WilsonAveragedBlock.density n s).continuous.comp
          (continuous_const.prodMk (continuous_rootedSection n V)))⟩

lemma rootWeight_pos (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (u : RootConfig n) : 0<rootWeight R hn s V u :=
  mul_pos (prior_pos R hn _) (SU2WilsonAveragedBlock.density_pos n s _)

def normalizer (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) : ℝ := ∫u : RootConfig n,rootWeight R hn s V u

lemma normalizer_pos (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) : 0<normalizer R hn s V :=
  WilsonBlockElimination.partition_pos volume (rootWeight R hn s V) (rootWeight_pos R hn s V)

lemma normalizer_chart (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) : normalizer R hn s V=
      ∫X : Tangent n in logDomain (RootIndex n),chartDensity R hn s V X := by
  have h := SU2HaarLaplace.integral_chart (rootWeight R hn s V)
    (rootWeight R hn s V).continuous.aestronglyMeasurable
  change normalizer R hn s V=_ at h
  rw [h]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi (fun _=>measurableSet_ball))
  intro X _
  change _=productJacobian X*prior R hn (rootedChart n V X)*
    SU2WilsonAveragedBlock.density n s (V,rootedChart n V X)
  change productJacobian X*(prior R hn (rootedChart n V X)*
    SU2WilsonAveragedBlock.density n s (V,rootedChart n V X))=_
  ring


lemma integral_normalized_chartDensity (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) :
    (∫X : Tangent n in logDomain (RootIndex n),
      chartDensity R hn s V X/normalizer R hn s V)=1 := by
  rw [integral_div,←normalizer_chart,div_self (normalizer_pos R hn s V).ne']



/-- Normalizing the next root law only adds a constant to its logarithmic action. -/
lemma normalized_log_second (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (X : Tangent n) :
    deriv (deriv (fun t : ℝ=>-Real.log
      (chartDensity R hn s V (t • X)/normalizer R hn s V))) 0=
        deriv (deriv (fun t : ℝ=>hamiltonian R hn s V (t • X))) 0 := by
  have he : (fun t : ℝ=>-Real.log
      (chartDensity R hn s V (t • X)/normalizer R hn s V))=ᶠ[𝓝 (0:ℝ)]
      (fun t : ℝ=>hamiltonian R hn s V (t • X)+
        (Real.log (normalizer R hn s V)-
          (Fintype.card (Link 4 n):ℝ)*Real.log (SU2WilsonAveragedKernel.rho s (1:ℍ) 1))) := by
    filter_upwards [SU2HaarLaplace.logDomain_smul_eventually X] with t ht
    rw [Real.log_div (chartDensity_pos R hn s V ht).ne'
      (normalizer_pos R hn s V).ne',hamiltonian_log_density R hn s V ht]
    ring
  rw [he.deriv.deriv_eq,deriv_add_const']

/-- The genuine normalized next root density has a positive flat reserve at its
aligned reference. This is a pointwise second variation, not a gap on the entire
chart or a full-Haar marginal estimate. -/
theorem normalized_flat_reserve (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {δ : ℝ} (hδ : 4≤δ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/
        (2*SU2WilsonAveragedStiffness.uniformConditionalRate 4))^2≤R.β) (X : Tangent n) :
    (2*SU2WilsonAveragedStiffness.uniformConditionalRate 4*R.β+2/3)*
      SU2HaarLaplace.coordinateMass X≤
        deriv (deriv (fun t : ℝ=>-Real.log
          (chartDensity R hn (δ*R.β) V (t • X)/normalizer R hn (δ*R.β) V))) 0 := by
  rw [normalized_log_second]
  exact hamiltonian_flat_reserve R hn hδ V hbase hflat hthermal hr1 hR hb hβ X

end Mettapedia.QuantumTheory.YangMills.WilsonRegularCurrent
