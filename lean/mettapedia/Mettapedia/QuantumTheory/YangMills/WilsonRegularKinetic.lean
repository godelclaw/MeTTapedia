/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularSchur
import Mettapedia.QuantumTheory.YangMills.WilsonHaarSchurResponse
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingFlat

/-!
# Physical kinetic lower bounds for regular Wilson output curvature

At every flat retained field, the complete primitive joint Hessian splits
into beta times the classical real row form, the normalized-kernel radial
correction, and the logarithmic Haar correction. The last two terms are
nonnegative at the aligned flat reference. Minimizing over any free input
region therefore bounds its finite-temperature Schur form below by the
unrestricted classical Gaussian elimination cost:

  Schur(B) >= 2*beta*generatedQuadratic(n,0,4,V,B)
           = beta*integerQuadratic(0,V,B)
           >= (beta/9)*fieldEnergy(V,imaginary B).

The integer quadratic form retains every color and winding term; no
trivial-holonomy assumption is made. Index zero here is one integration.
Every output tangent, including zero entries, is represented by the
existing unit-frame rotation, so the resulting output Hessian bounds
hold for all tangents. All contact and normalizer terms are retained.

For the actual fixed regular-chart output ratio, the previous spatial
response estimate supplies a debit epsilon*beta*sum_l norm(B_l)^2 at
beta >= (K(p)*V4(eta/4)/epsilon)^2. All Chart hypotheses and thermal
radius/exterior assumptions remain; agreement with primitive chart
integrals still requires radius and exterior at most cutoff/2.
The coefficient 1/9 and the threshold are independent of volume, free
region, admissible exterior, flat background and rotation frames.

The error remains relative to counting mass. This does not prove a
forward massless kinetic-relative bound, a curved generated-reference
comparison, full-Haar reconstruction, a fresh sourced-partition bound
or a repeated-scale reserve. The conditioned law is not replaced by a
full Gaussian: its score variance is bounded by the previously proved
product-ball Brascamp--Lieb inequality, then compared variationally.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion ContDiff Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularKinetic
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonBlockPilot SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedNormalizer
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedLaplace SU2WilsonAveragedHaarHistory
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonKernelOutputResponse WilsonGeneratedFisher WilsonConditionalCenter
open WilsonFlatKineticElimination WilsonFlatKineticComparison
open SU2WilsonAveragedNormalizerHessian WilsonDyadicGeometry WilsonCurrentWard
open SU2WilsonAveragedSmallFieldHessian
open Mettapedia.Analysis
open Mettapedia.ProbabilityTheory.LogConcave

def frameVector (a : Frame) : Vector := vectorL (generator a)

lemma imaginary_frameVector (a : Frame) : imaginary (frameVector a)=generator a := by
  rw [frameVector,imaginary_vectorL]
  apply Quaternion.ext <;> simp [generator_re]

lemma norm_frameVector (a : Frame) : ‖frameVector a‖=1 := by
  rw [←norm_imaginary,imaginary_frameVector]
  exact norm_quaternion a.1

lemma exists_frameVector (v : Vector) (hv : ‖v‖=1) :
    ∃a : Frame,frameVector a=v := by
  let u : SU2 := ⟨matrix (imaginary v),matrix_mem _ (by rwa [norm_imaginary])⟩
  have hu : quaternion u=imaginary v := by
    apply matrix_injective
    rw [matrix_quaternion]
  have hz : SU2WilsonBlockIntegration.Thermal.scalar u=0 := by
    rw [scalar_eq_quaternion_re,hu,imaginary_re]
  refine ⟨⟨u,hz⟩,?_⟩
  change vectorL (quaternion u)=v
  rw [hu,vectorL_imaginary]

lemma exists_scaled_frameVector (v : Vector) :
    ∃a : Frame,‖v‖ • frameVector a=v := by
  by_cases hv : v=0
  · obtain ⟨a,ha⟩ := exists_frameVector (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
    exact ⟨a,by simp [hv]⟩
  · have hn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
    obtain ⟨a,ha⟩ := exists_frameVector (‖v‖⁻¹ • v) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),inv_mul_cancel₀ hn])
    exact ⟨a,by rw [ha,smul_smul,mul_inv_cancel₀ hn,one_smul]⟩

lemma flow_eq_expChart (a : Frame) (t : ℝ) : flow a t=expChart (t • frameVector a) := by
  apply quaternion_injective
  rw [quaternion_flow,quaternion_expChart,map_smul,imaginary_frameVector,
    Quaternion.exp_of_re_eq_zero _ (by simp [generator_re])]
  simp only [norm_smul,Real.norm_eq_abs,show ‖generator a‖=1 from norm_quaternion a.1,mul_one]
  by_cases ht : t=0
  · simp [ht]
  by_cases hp : 0≤t
  · rw [abs_of_nonneg hp,smul_smul,div_mul_cancel₀ _ ht]
    simp only [←Quaternion.coe_mul_eq_smul,mul_one]
  · rw [abs_of_neg (lt_of_not_ge hp),Real.cos_neg,Real.sin_neg,smul_smul]
    have he : (-Real.sin t / -t)*t=Real.sin t := by field_simp
    rw [he]
    simp only [←Quaternion.coe_mul_eq_smul,mul_one]

def outputTangent (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    Link 4 R.n→Vector := fun l=>c l • frameVector (a l)

lemma rotation_eq_coarseRay (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (t : ℝ) : rotation a c t R.retained=
      WilsonHaarSchurResponse.coarseRay R.n R.retained (outputTangent R a c) t := by
  funext l
  simp only [rotation,flow_eq_expChart,WilsonHaarSchurResponse.coarseRay,
    leftVariation,vectorL_imaginary,outputTangent,smul_smul,mul_comm]

lemma outputTangent_mass (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    (∑l,‖outputTangent R a c l‖^2)=∑l,c l^2 := by
  simp only [outputTangent,norm_smul,Real.norm_eq_abs,norm_frameVector,mul_one,sq_abs]

lemma jointRay_decomposition (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (X : Tangent R.n) (t : ℝ) :
    jointRay R a c X t=
      R.β*WilsonHaarSchurResponse.classicalRay R.n 0 R.α R.retained (outputTangent R a c) X t+
        WilsonHaarSchurResponse.normalizerRay R.n 0 (R.α*R.β) R.retained X t+
          ∑i,haarPotential ((t • X) i) := by
  rw [jointRay_primitive]
  simp_rw [relativeKernelCost_eq]
  rw [Finset.sum_add_distrib,←add_assoc]
  change R.β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex R.n)
      (rootedChart R.n R.retained (t • X))+
      (∑l,(R.α*R.β)*(‖mean (rootedChart R.n R.retained (t • X)) l‖-
        SU2WilsonAveragedKernel.pairing (rotation a c t R.retained l)
          (mean (rootedChart R.n R.retained (t • X)) l)))+
      (∑l,radialRemainder (R.α*R.β) ‖mean (rootedChart R.n R.retained (t • X)) l‖)+_= _
  rw [←Finset.mul_sum,rotation_eq_coarseRay]
  change R.β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex R.n)
      (rootedChart R.n R.retained (t • X))+
      (R.α*R.β)*softPenalty
        (WilsonHaarSchurResponse.coarseRay R.n R.retained (outputTangent R a c) t)
        (rootedChart R.n R.retained (t • X))+
      (∑l,radialRemainder (R.α*R.β) ‖mean (rootedChart R.n R.retained (t • X)) l‖)+_= _
  unfold WilsonHaarSchurResponse.classicalRay WilsonHaarSchurResponse.normalizerRay
  change _=R.β*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex R.n)
      (rootedChart R.n R.retained (t • X))+
      R.α*softPenalty
        (WilsonHaarSchurResponse.coarseRay R.n R.retained (outputTangent R a c) t)
        (rootedChart R.n R.retained (t • X)))+
      (∑l,radialRemainder (R.α*R.β) ‖mean (rootedChart R.n R.retained (t • X)) l‖)+_
  ring

lemma jointRay_second_decomposition (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0) (X : Tangent R.n) :
    deriv (deriv (jointRay R a c X)) 0=
      R.β*‖rowL R.n 0 R.α R.retained (outputTangent R a c,X)‖^2+
        deriv (deriv (WilsonHaarSchurResponse.normalizerRay R.n 0 (R.α*R.β) R.retained X)) 0+
          (2/3:ℝ)*∑i,‖X i‖^2 := by
  have hc := WilsonHaarSchurResponse.classicalRay_regular R.n 0 R.α R.retained
    (outputTangent R a c) X
  have hn := WilsonHaarSchurResponse.normalizerRay_regular R.n 0 (R.α*R.β) R.retained X
  have hh : ContDiffAt ℝ 2 (fun t : ℝ=>∑i,haarPotential (t • X i)) 0 :=
    ContDiffAt.sum (fun i _=>contDiffAt_haarPotential_line (X i))
  have he : jointRay R a c X=(fun t=>
      R.β*WilsonHaarSchurResponse.classicalRay R.n 0 R.α R.retained (outputTangent R a c) X t+
        WilsonHaarSchurResponse.normalizerRay R.n 0 (R.α*R.β) R.retained X t+
          ∑i,haarPotential (t • X i)) := funext (jointRay_decomposition R a c X)
  rw [he,deriv_deriv_add_of_contDiffAt ((contDiffAt_const.mul hc).add hn) hh,
    deriv_deriv_add_of_contDiffAt (contDiffAt_const.mul hc) hn,deriv2_const_mul,
    selectedHaar_ray_second]
  have hj := (joint_hessian (j:=0) (show 0≤R.α by linarith [R.width_lower]) R.retained hflat
    (outputTangent R a c,X)).deriv
  change deriv (deriv (WilsonHaarSchurResponse.classicalRay R.n 0 R.α R.retained
    (outputTangent R a c) X)) 0=_ at hj
  rw [hj]

lemma jointRay_second_ge_rows (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0) (X : Tangent R.n) :
    R.β*‖rowL R.n 0 R.α R.retained (outputTangent R a c,X)‖^2≤
      deriv (deriv (jointRay R a c X)) 0 := by
  rw [jointRay_second_decomposition R a c hflat X]
  have hn := WilsonHaarSchurResponse.normalizerRay_second_nonneg R.n 0
    (show 0≤R.α*R.β by nlinarith [R.width_lower,R.coupling]) R.retained hflat X
  have hh : 0≤∑i,‖X i‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  linarith only [hn,hh]

lemma rowL_four_le (R : Chart)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0)
    (B : Link 4 R.n→Vector) (X : Tangent R.n) :
    ‖rowL R.n 0 4 R.retained (B,X)‖^2≤‖rowL R.n 0 R.α R.retained (B,X)‖^2 := by
  rw [rowL_norm_sq (by norm_num) R.n 0 R.retained hflat,
    rowL_norm_sq (show 0≤R.α by linarith [R.width_lower]) R.n 0 R.retained hflat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right R.width_lower
    (jetPenalty_nonneg _ _ _ _))

lemma generatedQuadratic_le_trial (n j : ℕ) (α : ℝ) (V : Field n)
    (B : Link 4 n→Vector) (X : HistoryTangent n j) :
    2*generatedQuadratic n j α V B≤‖rowL n j α V (B,X)‖^2 := by
  have h := Mettapedia.Analysis.HilbertQuadraticElimination.eliminated_le
    (noiseRows n j α V) (retainedRows n j α V B) X
  rw [←rowL_split] at h
  unfold generatedQuadratic
  linarith only [h]

theorem schur_ge_generated (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0) :
    2*R.β*generatedQuadratic R.n 0 4 R.retained (outputTangent R a c)≤schur R a c := by
  apply schur_lower
  intro X
  rw [←jointRay_second]
  have hg := mul_le_mul_of_nonneg_left (generatedQuadratic_le_trial R.n 0 4 R.retained
    (outputTangent R a c) (insertCoordinates R.region X)) (show 0≤R.β by linarith [R.coupling])
  have hm := mul_le_mul_of_nonneg_left (rowL_four_le R hflat
    (outputTangent R a c) (insertCoordinates R.region X)) (show 0≤R.β by linarith [R.coupling])
  have hh := jointRay_second_ge_rows R a c hflat (insertCoordinates R.region X)
  linarith only [hg,hm,hh]

theorem schur_ge_curvature (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0) :
    R.β/9*fieldEnergy R.retained (fun l=>imaginary (outputTangent R a c l))≤schur R a c := by
  have hg := generatedQuadratic_lower_four (α:=4) (by norm_num) R.n 0 R.retained hflat
    (outputTangent R a c)
  have hm := mul_le_mul_of_nonneg_left hg (show 0≤2*R.β by linarith [R.coupling])
  have hh := schur_ge_generated R a c hflat
  linarith only [hm,hh]

theorem schur_ge_kinetic_winding (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0) :
    R.β*WilsonKineticWinding.integerQuadratic 0 R.retained (outputTangent R a c)≤schur R a c := by
  rw [WilsonKineticWinding.integerQuadratic_eq_generated 0 R.retained hflat]
  nlinarith only [schur_ge_generated R a c hflat]

theorem output_curvature_ge_kinetic_winding (R : Chart)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    R.β*WilsonKineticWinding.integerQuadratic 0 R.retained (outputTangent R a c)-
      ε*R.β*(∑l,c l^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0 := by
  have hh := output_curvature_ge_schur_thermal R hthermal hr1 hR hb hε hβ a c
  have hk := schur_ge_kinetic_winding R a c hflat
  linarith only [hh,hk]


/-- Every tangent is represented, including zero entries. -/
lemma exists_outputTangent (R : Chart) (B : Link 4 R.n→Vector) :
    ∃a : Link 4 R.n→Frame,outputTangent R a (fun l=>‖B l‖)=B := by
  choose a ha using fun l=>exists_scaled_frameVector (B l)
  exact ⟨a,funext ha⟩

/-- The actual regular output response controls the complete kinetic/winding
form in every tangent direction, with a spatially summed counting error. -/
theorem output_curvature_ge_kinetic_winding_tangent (R : Chart)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β)
    (B : Link 4 R.n→Vector) :
    R.β*WilsonKineticWinding.integerQuadratic 0 R.retained B-
      ε*R.β*(∑l,‖B l‖^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R
        (WilsonHaarSchurResponse.coarseRay R.n R.retained B t)))) 0 := by
  obtain ⟨a,ha⟩ := exists_outputTangent R B
  have hh := output_curvature_ge_kinetic_winding R hflat hthermal hr1 hR hb hε hβ a
    (fun l=>‖B l‖)
  simpa only [rotation_eq_coarseRay,ha] using hh


/-- Physical-curvature consequence; the debit is still counting mass and
cannot be absorbed in forward massless directions without another input. -/
theorem output_curvature_ge_curvature_tangent (R : Chart)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β)
    (B : Link 4 R.n→Vector) :
    R.β/9*fieldEnergy R.retained (fun l=>imaginary (B l))-
      ε*R.β*(∑l,‖B l‖^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R
        (WilsonHaarSchurResponse.coarseRay R.n R.retained B t)))) 0 := by
  obtain ⟨a,ha⟩ := exists_outputTangent R B
  have hh := output_curvature_ge_schur_thermal R hthermal hr1 hR hb hε hβ a
    (fun l=>‖B l‖)
  have hk := schur_ge_curvature R a (fun l=>‖B l‖) hflat
  simp only [rotation_eq_coarseRay,ha] at hh hk
  linarith only [hh,hk]


end Mettapedia.QuantumTheory.YangMills.WilsonRegularKinetic
