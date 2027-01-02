/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
import Mettapedia.ProbabilityTheory.FiniteRangeResolvent
import Mettapedia.Analysis.AffineQuadraticElimination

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
  refine congrArg (fun q : ℍ => (1/16:ℝ) • q) ?_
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

section RegionalSourceRows

open Mettapedia.Analysis.HilbertQuadraticElimination

/-- Euclidean coordinates of the complete current noise row map, so
disjoint link masks act on orthogonal coordinate subspaces. -/
def euclideanRows (n j : ℕ) (α δ : ℝ) (V : Field n) :
    EuclideanSpace ℝ (CoordinateIndex n) →L[ℝ] CurrentRows n j :=
  ((rawRows n j α δ V).comp
    (WithLp.linearEquiv 2 ℝ (CoordinateIndex n → ℝ)).toLinearMap).toContinuousLinearMap

theorem euclideanRows_frozen_bounds {α δ : ℝ} (hα : 4 ≤ α) (hαu : α ≤ 8)
    (hδ : 4 ≤ δ) (hδu : δ ≤ 8) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) :
    (∀ x, (4 * SU2WilsonAveragedStiffness.uniformConditionalRate 4) * ‖x‖ ^ 2 ≤
      ‖euclideanRows n j α δ V x‖ ^ 2) ∧ ‖euclideanRows n j α δ V‖ ^ 2 ≤ 10 := by
  have hlo (x : EuclideanSpace ℝ (CoordinateIndex n)) := rawRows_gap hα hδ n j V hV x.ofLp
  refine ⟨fun x => ?_, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq]
    exact hlo x
  have hh (x : EuclideanSpace ℝ (CoordinateIndex n)) :
      ‖euclideanRows n j α δ V x‖ ≤ Real.sqrt 10 * ‖x‖ := by
    have h := rawRows_upper (by linarith : 0 ≤ α) (by linarith : 0 ≤ δ) n j V x.ofLp
    have hnorm : ‖euclideanRows n j α δ V x‖ ^ 2 ≤ 10 * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun i _ => sq_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] using hnorm
  simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] using
    pow_le_pow_left₀ (norm_nonneg _) ((euclideanRows n j α δ V).opNorm_le_bound (by positivity) hh) 2

/-- The marked physical curl rows divided by three are a contraction of
the complete reference rows. The outgoing mismatch enters the affine
conditional cost and contributes no direct physical curl. -/
theorem exists_physical_row_read {α δ : ℝ} (hα : 4 ≤ α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∃ C : CurrentRows n j →L[ℝ] EuclideanSpace ℝ (↥T × Fin 3), ‖C‖ ≤ 1 ∧
      ∀ (x : EuclideanSpace ℝ (CoordinateIndex n)) (a : BoundaryTangent n),
        C (euclideanRows n j α δ V x + parentRows n j δ a) =
          WithLp.toLp 2 (scaledSourceRows n V T x.ofLp) := by
  let P := (priorRows n j α V).comp (coordinates n)
  let A := (WithLp.linearEquiv 2 ℝ ((↥T × Fin 3) → ℝ)).symm.toLinearMap.comp (scaledSourceRows n V T)
  have hdom (x : CoordinateIndex n → ℝ) : ‖A x‖ ≤ ‖P x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (scaledSourceRows n V T x)‖ ^ 2 ≤ ‖P x‖ ^ 2
    have hg := generatedQuadratic_lower_four hα (doubleIndex n) j (referenceLift V)
      (referenceFamily_flat n V hV 1) (rootVectorL n (coordinates n x))
    have hs := selectedEnergy_le (referenceLift V) T
      (rootJet n (coordinates n x))
    change (1 / 18 : ℝ) * fieldEnergy (referenceLift V)
      (fun e => imaginary (vectorL (rootJet n (coordinates n x) e))) ≤ _ at hg
    rw [imaginary_rootJet] at hg
    have hr : ‖P x‖ ^ 2 =
        2 * generatedQuadratic (doubleIndex n) j α (referenceLift V)
          (rootVectorL n (coordinates n x)) := by
      unfold P priorRows residualL generatedQuadratic eliminated Mettapedia.Analysis.HilbertQuadraticElimination.residual
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe]
      ring
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (scaledSourceRows n V T x i) ^ 2) ≤ ‖P x‖ ^ 2
    rw [scaledSourceRows_mass, hr]
    linarith only [hg, hs]
  obtain ⟨R, hR, hRP⟩ := exists_contractive_row_factor P A hdom
  let fst : CurrentRows n j →L[ℝ] Rows (doubleIndex n) j :=
    ((LinearMap.fst ℝ (Rows (doubleIndex n) j) (MeanRows n)).comp
      (WithLp.linearEquiv 2 ℝ (Rows (doubleIndex n) j × MeanRows n)).toLinearMap).toContinuousLinearMap
  have hf (z : CurrentRows n j) : ‖fst z‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨R.comp fst, ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_, ?_⟩
  · intro z
    rw [one_mul]
    exact ((R.le_opNorm (fst z)).trans (by simpa using mul_le_mul_of_nonneg_right hR (norm_nonneg _))).trans
      (hf z)
  · intro x a
    change R (P x.ofLp + 0) = A x.ofLp
    rw [add_zero, hRP]

private def restrictRows {n : ℕ} (T : Finset (Plaquette 4 (doubleIndex n))) :
    EuclideanSpace ℝ ((↥(univ : Finset (Plaquette 4 (doubleIndex n)))) × Fin 3) →L[ℝ]
      EuclideanSpace ℝ (↥T × Fin 3) :=
  ((WithLp.linearEquiv 2 ℝ ((↥T × Fin 3) → ℝ)).symm.toLinearMap.comp
    ((LinearMap.pi fun p : ↥T × Fin 3 => LinearMap.proj (⟨p.1.val, mem_univ _⟩, p.2)).comp
      (WithLp.linearEquiv 2 ℝ _).toLinearMap)).toContinuousLinearMap

private theorem restrictRows_mass {n : ℕ} (T : Finset (Plaquette 4 (doubleIndex n)))
    (z : EuclideanSpace ℝ ((↥(univ : Finset (Plaquette 4 (doubleIndex n)))) × Fin 3)) :
    ‖restrictRows T z‖ ^ 2 = ∑ p ∈ T, ∑ k : Fin 3, (z (⟨p, mem_univ _⟩, k)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_coe_sort T (fun p => ∑ k : Fin 3, (z (⟨p, mem_univ _⟩, k)) ^ 2)

/-- Disjoint marked face sets read one common physical array. Their
contractions can be used simultaneously on different free masks without
counting a face more than once. -/
theorem exists_packed_physical_rows {ι : Type*} (s : Finset ι) {α δ : ℝ} (hα : 4 ≤ α)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : ι → Finset (Plaquette 4 (doubleIndex n))) (hT : Set.PairwiseDisjoint (↑s : Set ι) T) :
    ∃ C : ∀ i, CurrentRows n j →L[ℝ] EuclideanSpace ℝ (↥(T i) × Fin 3),
      (∀ i, ‖C i‖ ≤ 1) ∧ (∀ z, (∑ i ∈ s, ‖C i z‖ ^ 2) ≤ ‖z‖ ^ 2) ∧
      ∀ i (x : EuclideanSpace ℝ (CoordinateIndex n)) (a : BoundaryTangent n),
        C i (euclideanRows n j α δ V x + parentRows n j δ a) =
          WithLp.toLp 2 (scaledSourceRows n V (T i) x.ofLp) := by
  classical
  obtain ⟨C, hC, hread⟩ := exists_physical_row_read (δ := δ) hα n j V hV univ
  have hmass (z : CurrentRows n j) :
      (∑ p : Plaquette 4 (doubleIndex n), ∑ k : Fin 3, ((C z) (⟨p, mem_univ _⟩, k)) ^ 2) ≤
        ‖z‖ ^ 2 := by
    have hn : ‖C z‖ ≤ ‖z‖ := (C.le_opNorm z).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (norm_nonneg z))
    calc
      _ = ∑ p : ↥(univ : Finset (Plaquette 4 (doubleIndex n))), ∑ k : Fin 3, ((C z) (p, k)) ^ 2 :=
        (Finset.sum_coe_sort (univ : Finset (Plaquette 4 (doubleIndex n)))
          (fun p => ∑ k : Fin 3, ((C z) (⟨p, mem_univ _⟩, k)) ^ 2)).symm
      _ = ‖C z‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hn 2
  refine ⟨fun i => (restrictRows (T i)).comp C, ?_, ?_, ?_⟩
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖restrictRows (T i) (C z)‖ ^ 2 ≤ _
    rw [restrictRows_mass]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ (T i))
      (fun p _ _ => sum_nonneg fun k _ => sq_nonneg _)).trans (hmass z)
  · intro z
    simp only [ContinuousLinearMap.comp_apply, restrictRows_mass]
    rw [← Finset.sum_biUnion hT]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ (s.biUnion T))
      (fun p _ _ => sum_nonneg fun k _ => sq_nonneg _)).trans (hmass z)
  · intro i x a
    rw [ContinuousLinearMap.comp_apply, hread]
    ext p
    rfl

/-- Source debits for disjoint physical marks and orthogonal free masks
fit one flat Wilson reference budget, even with separate regional
minimizers. The bound is uniform through the Gaussian depth range. -/
theorem flat_packed_regional_source_gain {ι : Type*} (s : Finset ι) {α δ : ℝ}
    (hα : 4 ≤ α) (hαu : α ≤ 8) (hδ : 4 ≤ δ) (hδu : δ ≤ 8) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : ι → Finset (Plaquette 4 (doubleIndex n))) (hT : Set.PairwiseDisjoint (↑s : Set ι) T)
    (M : ι → Submodule ℝ (EuclideanSpace ℝ (CoordinateIndex n)))
    (hM : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ∀ u ∈ M i, ∀ w ∈ M k, ⟪u, w⟫_ℝ = 0) :
    let L := euclideanRows n j α δ V
    ∃ C : ∀ i, CurrentRows n j →L[ℝ] EuclideanSpace ℝ (↥(T i) × Fin 3),
      (∀ i (x : EuclideanSpace ℝ (CoordinateIndex n)) (a : BoundaryTangent n),
        C i (L x + parentRows n j δ a) = WithLp.toLp 2 (scaledSourceRows n V (T i) x.ofLp)) ∧
      ∀ {t : ℝ}, 0 ≤ t → t < 1 → ∀ (z : CurrentRows n j) (x : ∀ i, M i),
        (∑ i ∈ s, (eliminated (L.toLinearMap.comp (M i).subtype) z -
          (‖L (x i) + z‖ ^ 2 - t * ‖C i (L (x i) + z)‖ ^ 2))) ≤
          (t / (1 - t)) * (2 * (1 + 10 / (4 * SU2WilsonAveragedStiffness.uniformConditionalRate 4)) * ‖z‖ ^ 2) := by
  intro L
  obtain ⟨C, hC, hsum, hread⟩ := exists_packed_physical_rows (δ := δ) s hα n j V hV T hT
  have hg : 0 < 4 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 :=
    mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))
  have ⟨hlo, hhi⟩ := euclideanRows_frozen_bounds hα hαu hδ hδu n j V hV
  refine ⟨C, hread, fun ht ht₁ z x => ?_⟩
  have hb (w : EuclideanSpace ℝ (CoordinateIndex n)) := sum_projection_sq_le_of_orthogonal s M hM w
  have h := sum_masked_source_gain_le s M L C (m := 1) (q := 1) hg zero_le_one ht ht₁ hlo
    (fun w => by simpa only [one_mul] using hb w) (fun i _ => hC i)
    (fun y => by simpa only [one_mul] using hsum y) z x
  change ‖L‖ ^ 2 ≤ 10 at hhi
  exact h.trans (by
    simp only [one_mul]
    gcongr)

end RegionalSourceRows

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
