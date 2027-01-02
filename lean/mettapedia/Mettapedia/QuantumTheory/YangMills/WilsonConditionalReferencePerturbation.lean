/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceContacts
import Mathlib.LinearAlgebra.Matrix.BilinearForm
/-!
# Complete-reference Hessian as a spatial leading form plus a small error

The exact normalized Hessian equals the symmetric covariant principal form,
with the actual kernel and Haar correction retained, plus four explicit errors:
physical Wilson contact, pair second-action contact, differentiated connector
Gram terms, and the actual covariant Gram/principal defect. The last error keeps
both curvature and periodic winding contributions.

At the fixed spatial rate, its weighted rows are bounded by Kcurv*theta plus
Kwind*exp(-eta_g*L/8), with constants chosen before volume, reference index,
retained field, chart point and arbitrary local orthogonal frames.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Metric WithLp
open scoped Classical Quaternion InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferencePerturbation
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedResolvent SU2WilsonAveragedConditionalLocality SU2WilsonAveragedRegional
open SU2WilsonAveragedGaussianAnalytic WilsonGaussianSourceLocality
open WilsonCurvatureTransport WilsonConditionalReferenceLocality WilsonConditionalReference
open WilsonKineticLocality WilsonKineticReference WilsonKineticCalibration
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct WilsonCovariantPrincipalBound

/-! ## Exact covariant Gram entries -/

private def wordLinear {n : ℕ} (U : Link 4 n → SU2) (as : List Letter) :
    WilsonCovariantEnergy.Field n →ₗ[ℝ] WilsonCovariantEnergy.Field n where
  toFun := word U as
  map_add' := word_add U as
  map_smul' := by intro r f;exact word_smul U as r f

private def filterLinear {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (w : Site 4 n → List Letter) : WilsonCovariantEnergy.Field n →ₗ[ℝ] WilsonCovariantEnergy.Field n :=
  ∑ z : Site 4 n,a z • wordLinear U (w z)

private lemma filterLinear_apply {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (w : Site 4 n → List Letter) (f : WilsonCovariantEnergy.Field n) :
    filterLinear U a w f=WilsonCovariantCommutator.filter U univ a w f := by
  simp only [filterLinear,WilsonCovariantCommutator.filter,LinearMap.sum_apply,LinearMap.smul_apply,wordLinear]
  rfl

def gramLinear {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4) :
    WilsonCovariantEnergy.Field n →ₗ[ℝ] WilsonCovariantEnergy.Field n :=
  (filterLinear U (realCoefficient (fun z=>factorKernel n j μ ν 0 z) false)
    (fun z=>reverseWord (connectorWord 0 z))).comp
    (filterLinear U (realCoefficient (fun z=>factorKernel n j μ ν 0 z) false) (connectorWord 0))+
  (filterLinear U (realCoefficient (fun z=>factorKernel n j μ ν 0 z) true)
    (fun z=>reverseWord (connectorWord 0 z))).comp
    (filterLinear U (realCoefficient (fun z=>factorKernel n j μ ν 0 z) true) (connectorWord 0))

lemma gramLinear_apply {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : gramLinear j U μ ν f=referenceGram j U μ ν f := by
  simp only [gramLinear,LinearMap.add_apply,LinearMap.comp_apply,filterLinear_apply,
    referenceGram,kernelGram,kernelAdjoint,kernelFilter]

def gramEntry {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun:=fun v=>(gramLinear j U μ ν (Pi.single y v)) x
      map_add':=by intro a b;simp only [Pi.single_add,map_add,Pi.add_apply]
      map_smul':=by intro r a;simp only [Pi.single_smul,map_smul,Pi.smul_apply,RingHom.id_apply] }

lemma gramEntry_apply {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) (q : ℍ) : gramEntry j U μ ν x y q=referenceGram j U μ ν (Pi.single y q) x :=
  congrFun (gramLinear_apply j U μ ν (Pi.single y q)) x

lemma referenceGram_entries {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    referenceGram j U μ ν f x=∑ y : Site 4 n,gramEntry j U μ ν x y (f y) := by
  have hh := congrArg (fun g : WilsonCovariantEnergy.Field n=>g x)
    (show gramLinear j U μ ν (∑ y : Site 4 n,Pi.single y (f y))=
      ∑ y : Site 4 n,gramLinear j U μ ν (Pi.single y (f y)) by rw [map_sum])
  rw [Finset.univ_sum_single] at hh
  simpa only [gramLinear_apply,_root_.sum_apply,Finset.sum_apply,gramEntry_apply] using hh

def gramDefectEntry {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) : ℍ →L[ℝ] ℍ :=
  (if x=y then wilsonReserve • ContinuousLinearMap.id ℝ ℍ else 0)+
    gramEntry j U μ ν x y-principalEntry j U μ ν x y

lemma gramDefectEntry_apply {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) (q : ℍ) : gramDefectEntry j U μ ν x y q=
      (wilsonReserve • (Pi.single y q : WilsonCovariantEnergy.Field n)+
        referenceGram j U μ ν (Pi.single y q)-principalFilter j U μ ν (Pi.single y q)) x := by
  have hP : principalFilter j U μ ν (Pi.single y q) x=principalEntry j U μ ν x y q := by
    rw [principalFilter_entries]
    rw [sum_eq_single y]
    · simp
    · intro z _ hz;simp [Ne.symm hz]
    · simp
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,hP,gramDefectEntry,_root_.add_apply,_root_.sub_apply,gramEntry_apply]
  by_cases h : x=y
  · subst y;simp
  · simp [h]

lemma gramDefect_entries {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    (wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f) x=
      ∑ y : Site 4 n,gramDefectEntry j U μ ν x y (f y) := by
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
  rw [principalFilter_entries,referenceGram_entries]
  simp only [gramDefectEntry,_root_.add_apply,_root_.sub_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hd : (∑ y : Site 4 n,(if x=y then wilsonReserve • ContinuousLinearMap.id ℝ ℍ else 0) (f y))=
      wilsonReserve • f x := by
    rw [sum_eq_single x]
    · simp
    · intro y _ hy;simp [Ne.symm hy]
    · simp
  rw [hd]

lemma weightedNorm_single_center {n : ℕ} (η : ℝ) (y : Site 4 n) (q : ℍ) :
    weightedNorm η y (Pi.single y q)=‖q‖ := by
  have he : (fun x=>spatialWeight η y x • (Pi.single y q : WilsonCovariantEnergy.Field n) x)=Pi.single y q := by
    funext x
    by_cases h : y=x
    · subst x;simp [spatialWeight]
    · simp [h]
  rw [weightedNorm,he,countingNorm_single]

lemma weightedNorm_point {n : ℕ} (η : ℝ) (o x : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    Real.exp (η*dist (x,(0:Fin 4)) (o,(0:Fin 4)))*‖f x‖≤weightedNorm η o f := by
  have hh := norm_le_countingNorm (fun y=>spatialWeight η o y • f y) x
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),spatialWeight,weightedNorm] using hh

lemma gramDefectEntry_norm {n : ℕ} (η : ℝ) (hη : 0≤η) (hηsmall : η≤WilsonKineticResponse.responseRate/4)
    (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4) {θ : ℝ} (hθ : 0≤θ)
    (hreg : Regular U θ) (x y : Site 4 n) :
    ‖gramDefectEntry j U μ ν x y‖≤defectBudget n θ*
      Real.exp (-η*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
  apply (gramDefectEntry j U μ ν x y).opNorm_le_bound (by positivity [WilsonCovariantPrincipalBound.defectBudget_nonneg n hθ])
  intro q
  have hh := referenceGram_principal_error η hη hηsmall y j U μ ν θ hθ hreg (Pi.single y q)
  rw [weightedNorm_single_center] at hh
  have hp := (weightedNorm_point η y x
    (wilsonReserve • (Pi.single y q : WilsonCovariantEnergy.Field n)+
      referenceGram j U μ ν (Pi.single y q)-principalFilter j U μ ν (Pi.single y q))).trans hh
  rw [←gramDefectEntry_apply] at hp
  have hd : 0<Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := Real.exp_pos _
  have he : Real.exp (-η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))=
      (Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4))))⁻¹ := by rw [neg_mul,Real.exp_neg]
  rw [he]
  have h : ‖gramDefectEntry j U μ ν x y q‖≤
      (defectBudget n θ*‖q‖)/Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4))) :=
    (le_div_iff₀ hd).mpr (by simpa only [defectBudget,mul_comm] using hp)
  exact h.trans_eq (by ring)

lemma gramDefectEntry_weighted (η : ℝ) (hη : 0≤η) (hηsmall : 2*η≤WilsonKineticResponse.responseRate/4)
    {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4) {θ : ℝ} (hθ : 0≤θ)
    (hreg : Regular U θ) (x y : Site 4 n) :
    Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*‖gramDefectEntry j U μ ν x y‖≤
      defectBudget n θ*Real.exp (-η*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
  have hh := mul_le_mul_of_nonneg_left (gramDefectEntry_norm (2*η) (by positivity) hηsmall j U μ ν hθ hreg x y)
    (Real.exp_pos (η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))).le
  exact hh.trans_eq (by rw [mul_left_comm,←Real.exp_add];congr 2;ring)

lemma gramDefectEntry_weighted_row (η : ℝ) (hη : 0<η) (hηsmall : 2*η≤WilsonKineticResponse.responseRate/4)
    {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4) {θ : ℝ} (hθ : 0≤θ)
    (hreg : Regular U θ) (x : Site 4 n) :
    (∑ y : Site 4 n,Real.exp (η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
      ‖gramDefectEntry j U μ ν x y‖)≤defectBudget n θ*exponentialVolumeBound 4 η := by
  calc
    _≤∑ y : Site 4 n,defectBudget n θ*Real.exp (-η*dist (x,(0:Fin 4)) (y,(0:Fin 4))) :=
      sum_le_sum (fun y _=>gramDefectEntry_weighted η hη.le hηsmall j U μ ν hθ hreg x y)
    _=defectBudget n θ*(∑ y : Site 4 n,Real.exp (-η*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) := by rw [mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left (site_exp_count n hη x) (defectBudget_nonneg n hθ)

lemma gramDefectEntry_weighted_column (η : ℝ) (hη : 0<η) (hηsmall : 2*η≤WilsonKineticResponse.responseRate/4)
    {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4) {θ : ℝ} (hθ : 0≤θ)
    (hreg : Regular U θ) (y : Site 4 n) :
    (∑ x : Site 4 n,Real.exp (η*dist (y,(0:Fin 4)) (x,(0:Fin 4)))*
      ‖gramDefectEntry j U μ ν x y‖)≤defectBudget n θ*exponentialVolumeBound 4 η := by
  have hp (x : Site 4 n) := gramDefectEntry_weighted η hη.le hηsmall j U μ ν hθ hreg x y
  simp_rw [dist_comm (x := (y,(0:Fin 4)))]
  calc
    _≤∑ x : Site 4 n,defectBudget n θ*Real.exp (-η*dist (x,(0:Fin 4)) (y,(0:Fin 4))) :=
      sum_le_sum (fun x _=>hp x)
    _=defectBudget n θ*(∑ x : Site 4 n,Real.exp (-η*dist (y,(0:Fin 4)) (x,(0:Fin 4)))) := by
      simp_rw [dist_comm (x := (y,(0:Fin 4)))]
      rw [mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left (site_exp_count n hη y) (defectBudget_nonneg n hθ)

lemma twice_frozen_rate_le : 2*frozenSpatialRate≤WilsonKineticResponse.responseRate/4 := by
  have hh : frozenSpatialRate≤factorDecayRate/1024 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  unfold WilsonKineticResponse.responseRate
  linarith only [hh,factorDecayRate_pos.le]

def gramDefectPlaquette (n j : ℕ) (U : Link 4 (doubleIndex n) → SU2)
    (p q : Plaquette 4 (doubleIndex n)) : ℍ →L[ℝ] ℍ :=
  if p.2=q.2 then gramDefectEntry j U p.2.1.1 p.2.1.2 p.1 q.1 else 0

lemma gramDefectPlaquette_weighted_row (n j : ℕ) (U : Link 4 (doubleIndex n) → SU2)
    {θ : ℝ} (hθ : 0≤θ) (hreg : Regular U θ) (p : Plaquette 4 (doubleIndex n)) :
    (∑ q : Plaquette 4 (doubleIndex n),
      Real.exp (frozenSpatialRate*dist (plaquetteOrigin n p) (plaquetteOrigin n q))*
        ‖gramDefectPlaquette n j U p q‖)≤
      defectBudget (doubleIndex n) θ*exponentialVolumeBound 4 frozenSpatialRate := by
  have hd (q : Plaquette 4 (doubleIndex n)) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (plaquetteOrigin_dist n p q) frozenSpatialRate_pos.le)
  calc
    _≤∑ q : Plaquette 4 (doubleIndex n),
        Real.exp (frozenSpatialRate*dist (p.1,(0:Fin 4)) (q.1,(0:Fin 4)))*
          ‖gramDefectPlaquette n j U p q‖ :=
      sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hd q) (ContinuousLinearMap.opNorm_nonneg _))
    _=∑ y : Site 4 (doubleIndex n),Real.exp (frozenSpatialRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖gramDefectEntry j U p.2.1.1 p.2.1.2 p.1 y‖ := by
      simp only [Fintype.sum_prod_type,gramDefectPlaquette,apply_ite,ContinuousLinearMap.opNorm_zero,mul_zero]
      simp
    _≤_ := gramDefectEntry_weighted_row _ frozenSpatialRate_pos twice_frozen_rate_le j U _ _ hθ hreg _

lemma gramDefectPlaquette_weighted_column (n j : ℕ) (U : Link 4 (doubleIndex n) → SU2)
    {θ : ℝ} (hθ : 0≤θ) (hreg : Regular U θ) (q : Plaquette 4 (doubleIndex n)) :
    (∑ p : Plaquette 4 (doubleIndex n),
      Real.exp (frozenSpatialRate*dist (plaquetteOrigin n q) (plaquetteOrigin n p))*
        ‖gramDefectPlaquette n j U p q‖)≤
      defectBudget (doubleIndex n) θ*exponentialVolumeBound 4 frozenSpatialRate := by
  have hd (p : Plaquette 4 (doubleIndex n)) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (plaquetteOrigin_dist n q p) frozenSpatialRate_pos.le)
  calc
    _≤∑ p : Plaquette 4 (doubleIndex n),
        Real.exp (frozenSpatialRate*dist (q.1,(0:Fin 4)) (p.1,(0:Fin 4)))*
          ‖gramDefectPlaquette n j U p q‖ :=
      sum_le_sum (fun p _=>mul_le_mul_of_nonneg_right (hd p) (ContinuousLinearMap.opNorm_nonneg _))
    _=∑ x : Site 4 (doubleIndex n),Real.exp (frozenSpatialRate*dist (q.1,(0:Fin 4)) (x,(0:Fin 4)))*
        ‖gramDefectEntry j U q.2.1.1 q.2.1.2 x q.1‖ := by
      simp only [Fintype.sum_prod_type,gramDefectPlaquette,apply_ite,ContinuousLinearMap.opNorm_zero,mul_zero]
      simp
    _≤_ := gramDefectEntry_weighted_column _ frozenSpatialRate_pos twice_frozen_rate_le j U _ _ hθ hreg _

def gramDefectPlaquetteBudget (n : ℕ) (θ : ℝ) : ℝ :=
  defectBudget (doubleIndex n) θ*exponentialVolumeBound 4 frozenSpatialRate

lemma gramDefectPlaquetteBudget_nonneg (n : ℕ) {θ : ℝ} (hθ : 0≤θ) : 0≤gramDefectPlaquetteBudget n θ := by
  have hh := defectBudget_nonneg (doubleIndex n) hθ
  have hv := exponentialVolumeBound_ge_one frozenSpatialRate_pos
  unfold gramDefectPlaquetteBudget
  positivity

/-! ## The Gram defect in root coordinates -/

def gramDefectRootBlock (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (i k : RootIndex n) : Vector →L[ℝ] Vector :=
  ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),
    (ContinuousLinearMap.adjoint (physicalBlock n V B p i)).comp
      ((gramDefectPlaquette n j (rootedChart n V B) p q).comp (physicalBlock n V B q k))

lemma gramDefectRootBlock_norm_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    ‖gramDefectRootBlock n j V B i k‖≤
      ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),
        ‖physicalBlock n V B p i‖*‖gramDefectPlaquette n j (rootedChart n V B) p q‖*
          ‖physicalBlock n V B q k‖ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q _
  have h0 := ContinuousLinearMap.opNorm_comp_le
    (ContinuousLinearMap.adjoint (physicalBlock n V B p i))
    ((gramDefectPlaquette n j (rootedChart n V B) p q).comp (physicalBlock n V B q k))
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (gramDefectPlaquette n j (rootedChart n V B) p q) (physicalBlock n V B q k)
  rw [ContinuousLinearMap.adjoint.norm_map] at h0
  exact h0.trans ((mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg _)).trans_eq (by ring))

lemma gramDefectRootBlock_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (i : RootIndex n) :
    (∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖gramDefectRootBlock n j V B i k‖)≤24*Real.exp (2*frozenSpatialRate)*(gramDefectPlaquetteBudget n θ) := by
  have hreg : Regular (rootedChart n V B) θ := regular_of_plaquettes _ θ hθ hF
  let X (p : Plaquette 4 (doubleIndex n)) (k : RootIndex n) := ‖physicalBlock n V B p k‖
  let Y (p q : Plaquette 4 (doubleIndex n)) := ‖gramDefectPlaquette n j (rootedChart n V B) p q‖
  have hmid := weighted_convolution (plaquetteOrigin n) (plaquetteOrigin n) (rootOrigin n) Y X
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
    frozenSpatialRate_pos.le (show 0≤4*Real.exp frozenSpatialRate by positivity)
    (gramDefectPlaquette_weighted_row n j (rootedChart n V B) hθ hreg)
    (fun p => physicalBlock_weighted_row n V B p frozenSpatialRate frozenSpatialRate_pos.le)
  have houter := weighted_convolution (rootOrigin n) (plaquetteOrigin n) (rootOrigin n)
    (fun i p => X p i) (fun p k => ∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k)
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    frozenSpatialRate_pos.le (mul_nonneg (gramDefectPlaquetteBudget_nonneg n hθ) (by positivity))
    (fun i => physicalBlock_weighted_column n V B i frozenSpatialRate frozenSpatialRate_pos.le) hmid i
  calc
    _≤∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),X p i*Y p q*X q k) :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (gramDefectRootBlock_norm_le n j V B i k) (Real.exp_pos _).le)
    _=(∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),X p i*(∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k))) := by
      simp only [mul_sum,mul_assoc]
    _≤(6*Real.exp frozenSpatialRate)*((gramDefectPlaquetteBudget n θ)*(4*Real.exp frozenSpatialRate)) := houter
    _=_ := by rw [show 2*frozenSpatialRate=frozenSpatialRate+frozenSpatialRate by ring,Real.exp_add];ring

lemma gramDefectRootBlock_weighted_column (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (i : RootIndex n) :
    (∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖gramDefectRootBlock n j V B k i‖)≤24*Real.exp (2*frozenSpatialRate)*(gramDefectPlaquetteBudget n θ) := by
  have hreg : Regular (rootedChart n V B) θ := regular_of_plaquettes _ θ hθ hF
  let X (p : Plaquette 4 (doubleIndex n)) (k : RootIndex n) := ‖physicalBlock n V B p k‖
  let Y (p q : Plaquette 4 (doubleIndex n)) := ‖gramDefectPlaquette n j (rootedChart n V B) q p‖
  have hn (k : RootIndex n) : ‖gramDefectRootBlock n j V B k i‖≤
      ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),X p i*Y p q*X q k := by
    apply (gramDefectRootBlock_norm_le n j V B k i).trans_eq
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    dsimp only [X,Y]
    ring
  have hmid := weighted_convolution (plaquetteOrigin n) (plaquetteOrigin n) (rootOrigin n) Y X
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
    frozenSpatialRate_pos.le (show 0≤4*Real.exp frozenSpatialRate by positivity)
    (gramDefectPlaquette_weighted_column n j (rootedChart n V B) hθ hreg)
    (fun p => physicalBlock_weighted_row n V B p frozenSpatialRate frozenSpatialRate_pos.le)
  have houter := weighted_convolution (rootOrigin n) (plaquetteOrigin n) (rootOrigin n)
    (fun i p => X p i) (fun p k => ∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k)
    (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    frozenSpatialRate_pos.le (mul_nonneg (gramDefectPlaquetteBudget_nonneg n hθ) (by positivity))
    (fun i => physicalBlock_weighted_column n V B i frozenSpatialRate frozenSpatialRate_pos.le) hmid i
  calc
    _≤∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),X p i*Y p q*X q k) :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hn k) (Real.exp_pos _).le)
    _=(∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
        (∑ p : Plaquette 4 (doubleIndex n),X p i*(∑ q : Plaquette 4 (doubleIndex n),Y p q*X q k))) := by
      simp only [mul_sum,mul_assoc]
    _≤(6*Real.exp frozenSpatialRate)*((gramDefectPlaquetteBudget n θ)*(4*Real.exp frozenSpatialRate)) := houter
    _=_ := by rw [show 2*frozenSpatialRate=frozenSpatialRate+frozenSpatialRate by ring,Real.exp_add];ring

def gramDefectSymBlock (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    Vector →L[ℝ] Vector :=
  (1/2:ℝ) • (gramDefectRootBlock n j V B i k+ContinuousLinearMap.adjoint (gramDefectRootBlock n j V B k i))

lemma gramDefectSymBlock_adjoint (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    ContinuousLinearMap.adjoint (gramDefectSymBlock n j V B k i)=gramDefectSymBlock n j V B i k := by
  simp [gramDefectSymBlock,add_comm]

lemma gramDefectSymBlock_norm_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) (i k : RootIndex n) :
    ‖gramDefectSymBlock n j V B i k‖≤
      (1/2:ℝ)*(‖gramDefectRootBlock n j V B i k‖+‖gramDefectRootBlock n j V B k i‖) := by
  unfold gramDefectSymBlock
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])) (by norm_num)

lemma gramDefectSymBlock_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (i : RootIndex n) :
    (∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖gramDefectSymBlock n j V B i k‖)≤24*Real.exp (2*frozenSpatialRate)*(gramDefectPlaquetteBudget n θ) := by
  have hreg : Regular (rootedChart n V B) θ := regular_of_plaquettes _ θ hθ hF
  have h := sum_le_sum (fun k (_ : k∈(univ:Finset (RootIndex n))) =>
    mul_le_mul_of_nonneg_left (gramDefectSymBlock_norm_le n j V B i k)
      (Real.exp_pos (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))).le)
  have hr := gramDefectRootBlock_weighted_row n j V B hθ hF i
  have hc := gramDefectRootBlock_weighted_column n j V B hθ hF i
  have he : (∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
      ((1/2:ℝ)*(‖gramDefectRootBlock n j V B i k‖+‖gramDefectRootBlock n j V B k i‖)))=
      (1/2:ℝ)*((∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
        ‖gramDefectRootBlock n j V B i k‖)+
        (∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*
        ‖gramDefectRootBlock n j V B k i‖)) := by
    simp only [mul_add,sum_add_distrib,mul_sum]
    ring
  rw [he] at h
  linarith only [h,hr,hc]

lemma gramDefectRootBlock_form (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    (∑ i : RootIndex n,∑ k : RootIndex n,
      ⟪A i,gramDefectRootBlock n j V B i k (A k)⟫_ℝ)=
    ∑ p : Plaquette 4 (doubleIndex n),∑ q : Plaquette 4 (doubleIndex n),
      ⟪fderiv ℝ (physicalChord n V p) B A,
        gramDefectPlaquette n j (rootedChart n V B) p q (fderiv ℝ (physicalChord n V q) B A)⟫_ℝ := by
  calc
    _=∑ p,∑ q,⟪∑ i,physicalBlock n V B p i (A i),
        gramDefectPlaquette n j (rootedChart n V B) p q (∑ k,physicalBlock n V B q k (A k))⟫_ℝ :=
      finite_sandwich_form (physicalBlock n V B) (gramDefectPlaquette n j (rootedChart n V B)) A
    _=_ := by simp only [←physicalDerivative_eq_blocks]

lemma gramDefectSymBlock_form (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    (∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,gramDefectSymBlock n j V B i k (A k)⟫_ℝ)=
    ∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,gramDefectRootBlock n j V B i k (A k)⟫_ℝ := by
  have he : (∑ i : RootIndex n,∑ k : RootIndex n,
      ⟪A i,ContinuousLinearMap.adjoint (gramDefectRootBlock n j V B k i) (A k)⟫_ℝ)=
      ∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,gramDefectRootBlock n j V B i k (A k)⟫_ℝ := by
    simp only [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    exact Finset.sum_comm
  simp only [gramDefectSymBlock,smul_apply,add_apply,
    real_inner_smul_right,inner_add_right,mul_add,sum_add_distrib,←Finset.mul_sum]
  rw [he]
  ring

def gramDefectRootMatrix (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ := fun ia ka =>
  (⟪e ia.1 (unitFrame ia.2),gramDefectSymBlock n j V B ia.1 ka.1 (e ka.1 (unitFrame ka.2))⟫_ℝ:ℂ)

lemma gramDefectRootMatrix_hermitian (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : (gramDefectRootMatrix n j V B e).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨i,a⟩ ⟨k,b⟩
  simp only [gramDefectRootMatrix,Complex.star_def,Complex.conj_ofReal]
  refine congrArg Complex.ofReal ?_
  rw [←gramDefectSymBlock_adjoint n j V B k i,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]

lemma gramDefectRootMatrix_norm_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖gramDefectRootMatrix n j V B e ia ka‖≤‖gramDefectSymBlock n j V B ia.1 ka.1‖ := by
  rw [gramDefectRootMatrix,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤‖e ia.1 (unitFrame ia.2)‖*‖gramDefectSymBlock n j V B ia.1 ka.1 (e ka.1 (unitFrame ka.2))‖ :=
      abs_real_inner_le_norm _ _
    _≤‖e ia.1 (unitFrame ia.2)‖*(‖gramDefectSymBlock n j V B ia.1 ka.1‖*‖e ka.1 (unitFrame ka.2)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _=_ := by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,unitFrame_norm,unitFrame_norm,one_mul,mul_one]

lemma gramDefectRootMatrix_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,
      Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖gramDefectRootMatrix n j V B e ia ka‖)≤72*Real.exp (2*frozenSpatialRate)*(gramDefectPlaquetteBudget n θ) := by
  calc
    _≤∑ ka : RootIndex n×Fin 3,
        Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
          ‖gramDefectSymBlock n j V B ia.1 ka.1‖ :=
      sum_le_sum (fun ka _ => mul_le_mul_of_nonneg_left (gramDefectRootMatrix_norm_le n j V B e ia ka) (Real.exp_pos _).le)
    _=3*(∑ k : RootIndex n,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n k))*
        ‖gramDefectSymBlock n j V B ia.1 k‖) := by
      simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Finset.mul_sum]
    _≤3*(24*Real.exp (2*frozenSpatialRate)*(gramDefectPlaquetteBudget n θ)) :=
      mul_le_mul_of_nonneg_left (gramDefectSymBlock_weighted_row n j V B hθ hF ia.1) (by norm_num)
    _=_ := by ring

def gramDefectRootRowFactor : ℝ :=
  72*Real.exp (2*frozenSpatialRate)*exponentialVolumeBound 4 frozenSpatialRate

lemma gramDefectRootMatrix_weighted_bound (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖gramDefectRootMatrix n j V B e ia ka‖)≤gramDefectRootRowFactor*defectBudget (doubleIndex n) θ :=
  (gramDefectRootMatrix_weighted_row n j V B hθ hF e ia).trans_eq (by
    unfold gramDefectRootRowFactor gramDefectPlaquetteBudget
    ring)

def gramDefectFilter {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f

lemma gramDefectFilter_entries {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    gramDefectFilter j U μ ν f x=∑ y : Site 4 n,gramDefectEntry j U μ ν x y (f y) :=
  gramDefect_entries j U μ ν f x

lemma gramDefectSymBlock_filter (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    (∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,gramDefectSymBlock n j V B i k (A k)⟫_ℝ)=
    ∑ pl : Plane 4,WilsonCovariantEnergy.pairing
      (fun x => fderiv ℝ (physicalChord n V (x,pl)) B A)
      (gramDefectFilter j (rootedChart n V B) pl.1.1 pl.1.2
        (fun x => fderiv ℝ (physicalChord n V (x,pl)) B A)) := by
  rw [gramDefectSymBlock_form,gramDefectRootBlock_form]
  have hpq (p q : Plaquette 4 (doubleIndex n)) :
      ⟪fderiv ℝ (physicalChord n V p) B A,
        gramDefectPlaquette n j (rootedChart n V B) p q (fderiv ℝ (physicalChord n V q) B A)⟫_ℝ=
      if p.2=q.2 then ⟪fderiv ℝ (physicalChord n V p) B A,
        gramDefectEntry j (rootedChart n V B) p.2.1.1 p.2.1.2 p.1 q.1
          (fderiv ℝ (physicalChord n V q) B A)⟫_ℝ else 0 := by
    unfold gramDefectPlaquette
    split_ifs <;> simp
  simp_rw [hpq]
  simp only [Fintype.sum_prod_type,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [WilsonCovariantEnergy.pairing,gramDefectFilter_entries,inner_sum]
  exact Finset.sum_comm

open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
lemma gramDefectRootMatrix_real_quadratic (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (x : RootIndex n×Fin 3 → ℝ) :
    quadratic (gramDefectRootMatrix n j V B e) (realEmbed x)=
      ∑ i : RootIndex n,∑ k : RootIndex n,
        ⟪frameLift n e x i,gramDefectSymBlock n j V B i k (frameLift n e x k)⟫_ℝ := by
  simp only [quadratic,gramDefectRootMatrix,realEmbed,Matrix.mulVec,dotProduct,
    Complex.re_sum,Complex.mul_re,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Fintype.sum_prod_type,
    frameLift_eq_sum,map_sum,map_smul,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

lemma gramDefectRootMatrix_form (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (x : RootIndex n×Fin 3 → ℝ) :
    quadratic (gramDefectRootMatrix n j V B e) (realEmbed x)=
      ∑ pl : Plane 4,WilsonCovariantEnergy.pairing
        (fun y=>fderiv ℝ (physicalChord n V (y,pl)) B (frameLift n e x))
        (gramDefectFilter j (rootedChart n V B) pl.1.1 pl.1.2
          (fun y=>fderiv ℝ (physicalChord n V (y,pl)) B (frameLift n e x))) := by
  rw [gramDefectRootMatrix_real_quadratic,gramDefectSymBlock_filter]

open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open WilsonConditionalReferenceContacts WilsonConditionalReferenceCoercivity WilsonConditionalOperatorBounds
open WilsonConditionalCenter WilsonConditionalSources
open Mettapedia.ProbabilityTheory.LocalConvexity

/-! ## Complete Hessian decomposition and weighted error -/

lemma quadratic_add_matrix {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (z : ι → ℂ) :
    quadratic (A+B) z=quadratic A z+quadratic B z := by
  simp only [quadratic,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

lemma quadratic_real_bilin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℝ) :
    quadratic A (realEmbed x)=(A.map Complex.re).toBilin' x x := by
  simp only [quadratic,realEmbed,Matrix.toBilin'_apply',Matrix.map_apply,Matrix.mulVec,dotProduct,
    Complex.re_sum,Complex.mul_re,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

lemma real_hermitian_ext {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAR : ∀ i k,(A i k).im=0) (hBR : ∀ i k,(B i k).im=0)
    (hquad : ∀ x : ι → ℝ,quadratic A (realEmbed x)=quadratic B (realEmbed x)) : A=B := by
  have hAr : (A.map Complex.re).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i k
    have hh := congrArg Complex.re (hA.apply i k)
    simpa only [Matrix.map_apply,Complex.star_def,Complex.conj_re] using hh
  have hBr : (B.map Complex.re).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i k
    have hh := congrArg Complex.re (hB.apply i k)
    simpa only [Matrix.map_apply,Complex.star_def,Complex.conj_re] using hh
  have hdiag : ∀ x : ι → ℝ,(A.map Complex.re).toBilin' x x=(B.map Complex.re).toBilin' x x := by
    intro x
    exact (quadratic_real_bilin A x).symm.trans ((hquad x).trans (quadratic_real_bilin B x))
  have hh := LinearMap.BilinForm.ext_of_isSymm
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hAr) (Matrix.isSymm_toBilin'_iff_isSymm.mpr hBr)
    hdiag
  ext i k
  apply Complex.ext
  · have he := congrArg (fun F : LinearMap.BilinForm ℝ (ι → ℝ)=>F (Pi.single i 1) (Pi.single k 1)) hh
    simpa only [Matrix.toBilin'_single,Matrix.map_apply] using he
  · rw [hAR,hBR]

def completeMatrix (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  (β⁻¹:ℝ) • bilinearMatrix n (fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B) e

lemma completeMatrix_hermitian (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : (completeMatrix n j β α V B e).IsHermitian := by
  have hc := contDiffAt_positiveReferenceHamiltonian n j β α V B hr hrsmall hB
  apply (bilinearMatrix_hermitian n _ (fun A C=>(hc.isSymmSndFDerivAt (by norm_num)).eq A C) e).smul
  rfl

lemma positiveReferenceHamiltonian_eq_chart (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n) (X : Tangent n) :
    positiveReferenceHamiltonian n j β α V X=
      (β*wilsonReserve)*selectedEnergy n V univ X+β*pairEnergy n j V univ X+chartCorrection n β α V X := by
  rw [positiveReferenceHamiltonian_eq_primitive,chartCorrection_eq_source]
  simp only [sourceHamiltonian,one_mul]
  ring

lemma positiveReferenceHamiltonian_second_chart (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r) :
    fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B A A=
      (β*wilsonReserve)*fderiv ℝ (fderiv ℝ (selectedEnergy n V univ)) B A A+
        β*fderiv ℝ (fderiv ℝ (pairEnergy n j V univ)) B A A+
          fderiv ℝ (fderiv ℝ (chartCorrection n β α V)) B A A := by
  have hS : ContDiff ℝ 2 (selectedEnergy n V univ) := (contDiff_selectedEnergy n V univ).of_le (by simp)
  have hP : ContDiff ℝ 2 (pairEnergy n j V univ) := (contDiff_pairEnergy n j V univ).of_le (by simp)
  have hC := chartCorrection_contDiffAt n β α V B hr hrsmall hB
  have hcS : ContDiffAt ℝ 2 (fun t : ℝ=>(β*wilsonReserve)*selectedEnergy n V univ (B+t • A)) 0 := by fun_prop
  have hcP : ContDiffAt ℝ 2 (fun t : ℝ=>β*pairEnergy n j V univ (B+t • A)) 0 := by fun_prop
  have hcC : ContDiffAt ℝ 2 (fun t : ℝ=>chartCorrection n β α V (B+t • A)) 0 := by
    have hh : ContDiffAt ℝ 2 (chartCorrection n β α V) ((fun t : ℝ=>B+t • A) 0) := by simpa only [zero_smul,add_zero] using hC
    exact hh.comp (f := fun t : ℝ => B + t • A) (0:ℝ) ((contDiff_const.add (contDiff_id.smul_const A)).contDiffAt)
  rw [←deriv2_ray_at (contDiffAt_positiveReferenceHamiltonian n j β α V B hr hrsmall hB) A]
  have he : (fun t : ℝ=>positiveReferenceHamiltonian n j β α V (B+t • A))=
      (fun t=>((β*wilsonReserve)*selectedEnergy n V univ (B+t • A)+β*pairEnergy n j V univ (B+t • A))+
        chartCorrection n β α V (B+t • A)) := funext (fun t=>positiveReferenceHamiltonian_eq_chart n j β α V _)
  rw [he,deriv_deriv_add_of_contDiffAt (hcS.add hcP) hcC,
    deriv_deriv_add_of_contDiffAt hcS hcP,deriv2_const_mul,deriv2_const_mul,
    deriv2_ray_at hS.contDiffAt A,deriv2_ray_at hP.contDiffAt A,deriv2_ray_at hC A]

lemma referenceFilter_gram_identity {N : ℕ} (j : ℕ) (U : Link 4 N → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field N) :
    (∑ y : Site 4 N,∑ b : Bool,‖referenceFilter j U μ ν b f y‖^2)=pairing f (referenceGram j U μ ν f) := by
  rw [←kernelGram_reference,kernelGram_pairing,pairing_self,pairing_self]
  change (∑ y : Site 4 N,∑ b : Bool,‖referenceFilter j U μ ν b f y‖^2)=
    WilsonCovariantEnergy.energy (referenceFilter j U μ ν false f)+
      WilsonCovariantEnergy.energy (referenceFilter j U μ ν true f)
  simp only [Fintype.sum_bool,WilsonCovariantEnergy.energy,sum_add_distrib,add_comm]

lemma transportedRows_gram_exact (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    (∑ p : Plaquette 4 (doubleIndex n),∑ b : Bool,‖transportedRow n j V B A p b‖^2)=
      ∑ pl : Plane 4,pairing (fun y=>fderiv ℝ (physicalChord n V (y,pl)) B A)
        (referenceGram j (rootedChart n V B) pl.1.1 pl.1.2
          (fun y=>fderiv ℝ (physicalChord n V (y,pl)) B A)) := by
  calc
    _=∑ pl : Plane 4,∑ y : Site 4 (doubleIndex n),∑ b : Bool,
      ‖referenceFilter j (rootedChart n V B) pl.1.1 pl.1.2 b
        (fun y=>fderiv ℝ (physicalChord n V (y,pl)) B A) y‖^2 := by
      simp_rw [transportedRow_eq_referenceFilter]
      rw [Fintype.sum_prod_type,sum_comm]
    _=_ := sum_congr rfl (fun pl _=>referenceFilter_gram_identity j (rootedChart n V B) pl.1.1 pl.1.2 _)

lemma transported_principal_defect_identity (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n) :
    wilsonReserve*physicalDerivativeMass n V B A+
      (∑ p : Plaquette 4 (doubleIndex n),∑ b : Bool,‖transportedRow n j V B A p b‖^2)=
      (∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,leadingBlock n j V B i k (A k)⟫_ℝ)+
        (∑ i : RootIndex n,∑ k : RootIndex n,⟪A i,gramDefectSymBlock n j V B i k (A k)⟫_ℝ) := by
  rw [leadingBlock_principalFilter,gramDefectSymBlock_filter,transportedRows_gram_exact]
  have hm : physicalDerivativeMass n V B A=∑ pl : Plane 4,WilsonCovariantEnergy.energy
      (fun y=>fderiv ℝ (physicalChord n V (y,pl)) B A) := by
    unfold physicalDerivativeMass WilsonCovariantEnergy.energy
    rw [Fintype.sum_prod_type,sum_comm]
  rw [hm]
  simp only [gramDefectFilter,pairing_sub_right,pairing_add_right,pairing_smul_right,pairing_self,
    sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring

def errorMatrix (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  ((wilsonReserve:ℝ) • physicalContactMatrix n V B e+pairActionContactsMatrix n j V B univ e)+
    connectorPairsMatrix n j V B univ e+gramDefectRootMatrix n j V B e

lemma errorMatrix_hermitian (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : (errorMatrix n j V B e).IsHermitian := by
  have hp : ((wilsonReserve:ℝ) • physicalContactMatrix n V B e).IsHermitian := by
    apply (physicalContactMatrix_hermitian n V B e).smul
    rfl
  exact ((hp.add (pairActionContactsMatrix_hermitian n j V B univ e)).add
    (connectorPairsMatrix_hermitian n j V B univ e)).add (gramDefectRootMatrix_hermitian n j V B e)

lemma completeMatrix_real_decomposition (n j : ℕ) {β : ℝ} (hβ : β≠0) (α : ℝ)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) {r : ℝ}
    (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (x : RootIndex n×Fin 3 → ℝ) :
    quadratic (completeMatrix n j β α V B e) (realEmbed x)=
      quadratic (leadingHessianMatrix n j β α V B e+errorMatrix n j V B e) (realEmbed x) := by
  have ht := transported_principal_defect_identity n j V B (frameLift n e x)
  simp only [completeMatrix,leadingHessianMatrix,errorMatrix,quadratic_add_matrix,quadratic_real_scale,
    bilinearMatrix_real_quadratic,positiveReferenceHamiltonian_second_chart n j β α V B (frameLift n e x) hr hrsmall hB,
    selectedEnergy_hessian_contact,pairEnergy_hessian_transported,correctionMatrix,physicalContactMatrix,
    pairActionContactsMatrix,connectorPairsMatrix,leadingMatrix_real_quadratic,gramDefectRootMatrix_real_quadratic]
  field_simp [hβ]
  have hs := congrArg (fun t : ℝ=>β*t) ht
  nlinarith only [hs]

lemma completeMatrix_decomposition (n j : ℕ) {β : ℝ} (hβ : β≠0) (α : ℝ)
    (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) {r : ℝ}
    (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    completeMatrix n j β α V B e=leadingHessianMatrix n j β α V B e+errorMatrix n j V B e := by
  apply real_hermitian_ext _ _ (completeMatrix_hermitian n j β α V B hr hrsmall hB e)
    ((leadingHessianMatrix_hermitian n j β α V B hr hrsmall hB e).add (errorMatrix_hermitian n j V B e))
  · intro ia ka;simp [completeMatrix,bilinearMatrix]
  · intro ia ka;simp [leadingHessianMatrix,leadingMatrix,correctionMatrix,bilinearMatrix,errorMatrix,
      physicalContactMatrix,pairActionContactsMatrix,connectorPairsMatrix,gramDefectRootMatrix]
  · exact completeMatrix_real_decomposition n j hβ α V B hr hrsmall hB e

lemma frozen_le_precisionRowRate : frozenSpatialRate≤precisionRowRate := by
  have hf : frozenSpatialRate≤factorDecayRate/1024 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hg : factorDecayRate≤precisionDecayRate :=
    div_le_div_of_nonneg_right factorRadius_le_precision (by positivity : 0≤2*Real.pi)
  unfold precisionRowRate
  linarith only [hf,hg,precisionDecayRate_pos.le]

lemma frozen_le_contact_rate : frozenSpatialRate≤factorDecayRate/256 := by
  have hf : frozenSpatialRate≤factorDecayRate/1024 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  linarith only [hf,factorDecayRate_pos.le]

lemma physicalContactMatrix_frozen_row (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖physicalContactMatrix n V B e ia ka‖)≤physicalContactRowBudget*θ := by
  apply le_trans _ (physicalContactMatrix_weighted_row n V B hB hθ hF e ia)
  exact sum_le_sum (fun ka _=>mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right frozen_le_precisionRowRate dist_nonneg)) (norm_nonneg _))

def referenceErrorCurvatureBudget : ℝ :=
  wilsonReserve*physicalContactRowBudget+2*pairActionContactRowBudget+
    gramDefectRootRowFactor*WilsonCovariantFourierProduct.curvatureBudget

def referenceErrorWindingBudget : ℝ := gramDefectRootRowFactor*windingBudget

lemma referenceErrorCurvatureBudget_pos : 0<referenceErrorCurvatureBudget := by
  have hV := exponentialVolumeBound_ge_one frozenSpatialRate_pos
  have hR := exponentialVolumeBound_ge_one (by norm_num : (0:ℝ)<1)
  unfold referenceErrorCurvatureBudget physicalContactRowBudget pairActionContactRowBudget gramDefectRootRowFactor WilsonKineticResponse.pairResponseBudget
  positivity [wilsonReserve_pos,WilsonCovariantFourierProduct.curvatureBudget_pos,
    WilsonKineticResponse.responseOrder_pos 4]

lemma referenceErrorWindingBudget_pos : 0<referenceErrorWindingBudget := by
  have hV := exponentialVolumeBound_ge_one frozenSpatialRate_pos
  unfold referenceErrorWindingBudget gramDefectRootRowFactor
  positivity [windingBudget_pos]

lemma errorMatrix_norm_le (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖errorMatrix n j V B e ia ka‖≤
      wilsonReserve*‖physicalContactMatrix n V B e ia ka‖+
      ‖pairActionContactsMatrix n j V B univ e ia ka‖+
      ‖connectorPairsMatrix n j V B univ e ia ka‖+
      ‖gramDefectRootMatrix n j V B e ia ka‖ := by
  simp only [errorMatrix,Matrix.add_apply,Matrix.smul_apply]
  have h0 := norm_add_le (((wilsonReserve:ℝ) • physicalContactMatrix n V B e ia ka+
    pairActionContactsMatrix n j V B univ e ia ka)+connectorPairsMatrix n j V B univ e ia ka)
    (gramDefectRootMatrix n j V B e ia ka)
  have h1 := norm_add_le ((wilsonReserve:ℝ) • physicalContactMatrix n V B e ia ka+
    pairActionContactsMatrix n j V B univ e ia ka) (connectorPairsMatrix n j V B univ e ia ka)
  have h2 := norm_add_le ((wilsonReserve:ℝ) • physicalContactMatrix n V B e ia ka)
    (pairActionContactsMatrix n j V B univ e ia ka)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos wilsonReserve_pos] at h2
  linarith only [h0,h1,h2]

lemma errorMatrix_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖errorMatrix n j V B e ia ka‖)≤
        referenceErrorCurvatureBudget*θ+referenceErrorWindingBudget*
          Real.exp (-factorDecayRate*(doubleIndex n+3:ℝ)/8) := by
  let w (ka : RootIndex n×Fin 3) := Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))
  have h0 := physicalContactMatrix_frozen_row n V B hB hθ hF e ia
  have h1 := pairActionContactsMatrix_weighted_row n j V B hB hθ frozenSpatialRate_pos.le frozen_le_contact_rate hF univ e ia
  have h2 := connectorPairsMatrix_weighted_row n j V B hB hθ frozenSpatialRate_pos.le frozen_le_contact_rate hF univ e ia
  have h3 := gramDefectRootMatrix_weighted_bound n j V B hθ hF e ia
  calc
    _≤wilsonReserve*(∑ ka : RootIndex n×Fin 3,w ka*‖physicalContactMatrix n V B e ia ka‖)+
        (∑ ka : RootIndex n×Fin 3,w ka*‖pairActionContactsMatrix n j V B univ e ia ka‖)+
        (∑ ka : RootIndex n×Fin 3,w ka*‖connectorPairsMatrix n j V B univ e ia ka‖)+
        (∑ ka : RootIndex n×Fin 3,w ka*‖gramDefectRootMatrix n j V B e ia ka‖) := by
      have hh := sum_le_sum (fun ka (_ : ka∈(univ:Finset (RootIndex n×Fin 3)))=>
        mul_le_mul_of_nonneg_left (errorMatrix_norm_le n j V B e ia ka)
          (Real.exp_pos (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))).le)
      apply hh.trans_eq
      simp only [mul_add,sum_add_distrib]
      have hs : (∑ ka : RootIndex n×Fin 3,
          Real.exp (frozenSpatialRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*wilsonReserve*
            ‖physicalContactMatrix n V B e ia ka‖)=
          wilsonReserve*(∑ ka : RootIndex n×Fin 3,w ka*‖physicalContactMatrix n V B e ia ka‖) := by
        unfold w
        rw [mul_sum]
        apply sum_congr rfl
        intro ka _
        ring
      simp only [← mul_assoc]
      rw [hs]
    _≤wilsonReserve*(physicalContactRowBudget*θ)+pairActionContactRowBudget*θ+
        pairActionContactRowBudget*θ+gramDefectRootRowFactor*defectBudget (doubleIndex n) θ :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 wilsonReserve_pos.le) h1) h2) h3
    _=_ := by unfold referenceErrorCurvatureBudget referenceErrorWindingBudget defectBudget;ring

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferencePerturbation
