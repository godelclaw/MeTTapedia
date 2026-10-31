/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
import Mettapedia.ProbabilityTheory.FiniteRangeResolvent

/-!
# Uniform counting bounds for the complete Wilson Gaussian conditional

The zero-noise trial bounds the full generated Schur cost by alpha/2
times retained counting mass, independently of the number of finer
eliminations. The derivative of the actual ordered path mean at its unit
rooted reference is the canonical average: its connector derivatives vanish
because the rooted variation fixes every tree link. This identity and its
one-quarter squared-mass bound hold at every retained field.

Together these give squared current row norm at most (alpha+delta/4)
times root mass. On the frozen parameter window [4,8], the complete current precision
lies between 4*gamma and 10 at every flat retained field, before volume,
finer depth and tangent. Its inverse operator norm retains 1/beta.
All colors and the complete generated prior remain in the row map.

The upper bounds are algebraic estimates on the stated row model even at
curved retained fields. Identifying this model with the actual leading
Gaussian conditional, and the lower gap, require flatness. No spatial
inverse decay, finite-temperature generated Hessian bound, uniform Laplace
comparison, nonlinear source normalization or bad-field payment is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticBounds
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedLaplace WilsonFlatKineticComparison
open WilsonFlatKineticElimination WilsonFlatGaussianSources
open SU2WilsonAveragedPaths WilsonConditionalCoercivity

/-- With every eliminated variable zero, only the terminal retained mismatch survives. -/
lemma retained_penalty_norm_sq (n : ℕ) (V : Field n) :
    ∀ j (A : Link 4 n → Vector),
      (∑ r,‖penaltyL n V j (A,0) r‖^2)=∑ l,‖A l‖^2 := by
  intro j
  induction j with
  | zero =>
    intro A
    change (∑ l,‖imaginary (A l)-rootBlockL n V 0 l‖^2)=_
    simp [norm_imaginary]
  | succ j ih =>
    intro A
    change (∑ r : Link 4 (scaleIndex n (j+1)) ⊕ SU2WilsonAveragedGaussian.PenaltyRow n j,
      ‖penaltyL n V (j+1) (A,0) r‖^2)=_
    rw [Fintype.sum_sum_type]
    change (∑ l,‖finestL n j 0 l-
      rootBlockL (scaleIndex n (j+1)) (referenceFamily n V (j+1)) 0 l‖^2)+
      (∑ r,‖penaltyL n V j (A,0) r‖^2)=_
    simp [ih]

/-- The retained trial row has its exact penalty normalization at any retained field. -/
lemma retainedRows_norm_sq {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (V : Field n) (A : Link 4 n → Vector) :
    ‖retainedRows n j α V A‖^2=α*(∑ l,‖A l‖^2) := by
  change ‖rowL n j α V (A,0)‖^2=_
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  change (∑ p,‖curlL (referenceFamily n V (j+1)) (finestL n j 0) p‖^2)+
    (∑ r,‖Real.sqrt α • penaltyL n V j (A,0) r‖^2)=_
  simp only [map_zero,Pi.zero_apply,norm_zero,zero_pow (by decide : 2≠0),
    Finset.sum_const_zero,zero_add,norm_smul,mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hα,←Finset.mul_sum,
    retained_penalty_norm_sq]

/-- The full variational Schur cost has a depth-independent zero-noise upper bound. -/
theorem generatedQuadratic_upper {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (V : Field n) (A : Link 4 n → Vector) :
    generatedQuadratic n j α V A≤(α/2)*(∑ l,‖A l‖^2) := by
  have h := Mettapedia.Analysis.HilbertQuadraticElimination.eliminated_le
    (noiseRows n j α V) (retainedRows n j α V A) 0
  simp only [map_zero,zero_add,retainedRows_norm_sq hα] at h
  unfold generatedQuadratic
  linarith only [h]

/-- The physical rooted tangent vanishes on every actual tree link. -/
lemma rootJet_tree (n : ℕ) (a : Tangent n)
    (e : Link 4 (doubleIndex n)) (he : IsTree e) : rootJet n a e=0 := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|i
  · simp only [rootJet,rootedExtension,Equiv.symm_apply_apply]
  · exact False.elim (not_isTree_second l (by simpa only [blockIndexEquiv_second] using he))
  · simp only [rootJet,rootedExtension,Equiv.symm_apply_apply]
    rw [dite_eq_left (by simpa only [blockIndexEquiv_unused] using he)]

/-- The ordered common-endpoint connector is constant along the rooted Lie variation. -/
lemma connector_rootVariation (n : ℕ) (V : Field n) (a : Tangent n)
    (t : ℝ) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    connector (leftVariation (referenceLift V) (rootJet n a) t) x ε=
      connector (referenceLift V) x ε := by
  rw [SU2WilsonAveragedLinearization.connector_eq_coordinateGauge,
    SU2WilsonAveragedLinearization.connector_eq_coordinateGauge]
  have he := coordinateGauge_congr (leftVariation (referenceLift V) (rootJet n a) t)
    (referenceLift V) (fun e he => by
      simp only [leftVariation,rootJet_tree n a e he,map_zero,smul_zero,expChart_zero,one_mul])
  exact congrFun he _

/-- Every connector contribution vanishes on this rooted tangent, at any retained field. -/
lemma connectorCorrection_rootJet (n : ℕ) (V : Field n) (a : Tangent n) :
    connectorCorrection (referenceLift V) (rootJet n a)=0 := by
  funext x
  simp only [connectorCorrection,connectorJet]
  have he (ε : MaxwellAveragedBlock.Cell 4) :
      (fun t : ℝ => connector (leftVariation (referenceLift V) (rootJet n a) t) x ε)=
        fun _ : ℝ => connector (referenceLift V) x ε := by
    funext t
    exact connector_rootVariation n V a t x ε
  have hz (ε : MaxwellAveragedBlock.Cell 4) :
      leftJet (fun t : ℝ => connector (leftVariation (referenceLift V) (rootJet n a) t) x ε)=0 := by
    rw [he ε]
    simp [leftJet]
  simp only [hz,Finset.sum_const_zero,smul_zero,Pi.zero_apply]

/-- The actual path-mean derivative equals the canonical average at every rooted reference. -/
lemma rootBlockL_eq_canonicalBlock (n : ℕ) (V : Field n) (a : Tangent n) :
    rootBlockL n V a=canonicalBlock (referenceLift V) (rootJet n a) := by
  let U := leftVariation (referenceLift V) (rootJet n a)
  have hU := contDiffAt_leftVariation (referenceLift V) (rootJet n a)
  funext l
  have hm : HasDerivAt (fun t : ℝ => mean (rootedChart n V (t • a)) l)
      ((fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0) a) 0 := by
    have hc := ((contDiff_mean_rootedChart n V l).differentiable (by simp)).differentiableAt (x:=0) |>.hasFDerivAt
    have hc' : HasFDerivAt (fun b : Tangent n => mean (rootedChart n V b) l)
        (fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0) ((fun t : ℝ => t • a) 0) := by
      simpa only [zero_smul] using hc
    simpa only [Function.comp_def,id_eq,one_smul] using
      hc'.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).smul_const a)
  have hd := mean_hasDerivAt U hU l
  have hd' : HasDerivAt (fun t : ℝ => mean (rootedChart n V (t • a)) l)
      ((1/16 : ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4,
        deriv (fun t => quaternion (path (U t) l ε)) 0) 0 := by
    simpa only [U,rootVariation_eq] using hd
  change (fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0) a *
    star (quaternion (V l))=_
  rw [←hd'.unique hm,smul_mul_assoc,Finset.sum_mul]
  change (1/16 : ℝ) • _=(1/16 : ℝ) • _
  congr 1
  apply Finset.sum_congr rfl
  intro ε _
  have hpath : path (U 0) l ε=V l := by
    dsimp only [U]
    rw [leftVariation_zero,path_referenceLift]
  change deriv (fun t => quaternion (path (U t) l ε)) 0 * star (quaternion (V l))=_
  rw [←hpath]
  change leftJet (fun t => path (U t) l ε)=_
  rw [leftJet_path U hU l ε]
  have hz (x : Site 4 n) : leftJet (fun t => connector (U t) x ε)=0 := by
    have he : (fun t => connector (U t) x ε)=fun _ : ℝ => connector (referenceLift V) x ε := by
      funext t
      exact connector_rootVariation n V a t x ε
    rw [he]
    simp [leftJet]
  simp only [hz,U,leftVariation_zero,leftJet_leftVariation _ _ (rootJet_re_zero n a)]
  simp [adjointAction]

/-- The actual rooted path-mean derivative contracts squared counting mass by one quarter. -/
lemma rootBlockL_mass_le (n : ℕ) (V : Field n) (a : Tangent n) :
    countingMass (rootBlockL n V a)≤(1/4 : ℝ)*SU2HaarLaplace.coordinateMass a := by
  rw [rootBlockL_eq_canonicalBlock n V]
  simpa only [rootJet_mass] using countingMass_canonicalBlock_le (referenceLift V) (rootJet n a)

/-- The complete prior Schur residual and current mismatch have a depth-uniform counting upper bound. -/
theorem currentRows_upper {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (V : Field n) (a : Tangent n) :
    ‖currentRows n j α δ V a‖^2≤(α+δ/4)*SU2HaarLaplace.coordinateMass a := by
  rw [currentRows_norm hδ]
  have hg := generatedQuadratic_upper hα (doubleIndex n) j (referenceLift V) (rootVectorL n a)
  rw [rootVectorL_mass] at hg
  have hm := mul_le_mul_of_nonneg_left (rootBlockL_mass_le n V a) hδ
  nlinarith only [hg,hm]

/-- The exact flat Gaussian conditional has fixed lower and upper rates on the frozen window. -/
theorem currentRows_frozen_bounds {α δ : ℝ} (hα : 4≤α) (hαu : α≤8)
    (hδ : 4≤δ) (hδu : δ≤8) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : Tangent n) :
    4*SU2WilsonAveragedStiffness.uniformConditionalRate 4*SU2HaarLaplace.coordinateMass a≤
      ‖currentRows n j α δ V a‖^2 ∧
      ‖currentRows n j α δ V a‖^2≤10*SU2HaarLaplace.coordinateMass a := by
  refine ⟨currentRows_gap hα hδ n j V hV a,?_⟩
  have hu := currentRows_upper (by linarith : 0≤α) (by linarith : 0≤δ) n j V a
  have hm : 0≤SU2HaarLaplace.coordinateMass a := by
    unfold SU2HaarLaplace.coordinateMass
    positivity
  have hc : α+δ/4≤10 := by linarith only [hαu,hδu]
  exact hu.trans (mul_le_mul_of_nonneg_right hc hm)

/-- The same upper bound uses the actual real root-coordinate mass. -/
lemma rawRows_upper {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (V : Field n) (x : CoordinateIndex n → ℝ) :
    ‖rawRows n j α δ V x‖^2≤(α+δ/4)*(∑ i,x i^2) := by
  have h := currentRows_upper hα hδ n j V (coordinates n x)
  rwa [coordinate_mass] at h

open Mettapedia.ProbabilityTheory.GaussianRealRows
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

/-- The complexified real Gram precision keeps the same upper constant. -/
lemma current_precision_upper {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (V : Field n) (z : CoordinateIndex n → ℂ) :
    quadratic (gram (rawRows n j α δ V)) z≤(α+δ/4)*(∑ i,‖z i‖^2) := by
  rw [gram_quadratic,complex_mass,mul_add]
  exact add_le_add (rawRows_upper hα hδ n j V _) (rawRows_upper hα hδ n j V _)

/-- The complete current Gaussian precision has rates 4*gamma and 10, with no depth factor. -/
theorem current_precision_frozen_bounds {α δ : ℝ} (hα : 4≤α) (hαu : α≤8)
    (hδ : 4≤δ) (hδu : δ≤8) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (z : CoordinateIndex n → ℂ) :
    4*SU2WilsonAveragedStiffness.uniformConditionalRate 4*(∑ i,‖z i‖^2)≤
      quadratic (gram (rawRows n j α δ V)) z ∧
      quadratic (gram (rawRows n j α δ V)) z≤10*(∑ i,‖z i‖^2) := by
  refine ⟨gram_lower _ (rawRows_gap hα hδ n j V hV) z,?_⟩
  have hc : α+δ/4≤10 := by linarith only [hαu,hδu]
  exact (current_precision_upper (by linarith : 0≤α) (by linarith : 0≤δ) n j V z).trans
    (mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _ => sq_nonneg _)))

/-- The current row-model precision has its volume-independent Euclidean operator upper bound. -/
theorem current_precision_norm_le {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (V : Field n) :
    ‖gram (rawRows n j α δ V)‖≤α+δ/4 := by
  apply Mettapedia.ProbabilityTheory.FiniteRangeResolvent.norm_le_of_quadratic _
    (gram_isHermitian _) (by positivity)
  intro z
  have hz : 0≤quadratic (gram (rawRows n j α δ V)) z := by rw [gram_quadratic];positivity
  rw [abs_of_nonneg hz]
  exact current_precision_upper hα hδ n j V z

/-- The actual flat Gaussian inverse retains its physical inverse-coupling normalization. -/
theorem current_precision_inverse_norm {α δ β : ℝ} (hα : 4≤α) (hδ : 4≤δ)
    (hβ : 0<β) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ‖(β • gram (rawRows n j α δ V))⁻¹‖≤
      (β*(4*SU2WilsonAveragedStiffness.uniformConditionalRate 4))⁻¹ := by
  have hγ : 0<4*SU2WilsonAveragedStiffness.uniformConditionalRate 4 :=
    mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))
  have hp := (gram_posDef (rawRows n j α δ V) hγ (rawRows_gap hα hδ n j V hV)).smul hβ
  apply Mettapedia.ProbabilityTheory.FiniteRangeResolvent.inverse_norm_le _ hp (mul_pos hβ hγ)
  intro z
  rw [quadratic_real_scale]
  exact (by ring : β*(4*SU2WilsonAveragedStiffness.uniformConditionalRate 4)*(∑ i,‖z i‖^2)=
    β*((4*SU2WilsonAveragedStiffness.uniformConditionalRate 4)*(∑ i,‖z i‖^2))).le.trans
      (mul_le_mul_of_nonneg_left (gram_lower _ (rawRows_gap hα hδ n j V hV) z) hβ.le)

end Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticBounds
