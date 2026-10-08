/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates

/-!
# Logarithmic Wilson fluctuations on the rooted integration fiber

Each independent co-tree variable is expressed in the exact logarithmic
SU(2) chart. The section preserves the ordered coarse-link products for every
retained field. Its probability law is the original reduced Wilson law,
with the original coarse density as normalizer.

Relative to Euclidean volume on the product of logarithmic balls, the
negative log density is beta times the actual plaquette action minus the
logarithm of the normalized product Haar Jacobian. No Gaussian replacement
is involved in this measure identity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open scoped BigOperators ENNReal Classical Quaternion ContDiff
open MeasureTheory Set
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
open SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonDyadicGeometry

abbrev LogField (n : ℕ) := CoTreeLink n → Vector

def expField (n : ℕ) (A : LogField n) : Field n := fun l => expChart (A l)

/-- The actual rooted representative in logarithmic co-tree coordinates. -/
def sectionConfig (n : ℕ) (c : CoarseConfig n) (A : LogField n) : FineConfig n :=
  sectionField n c (expField n A)

@[simp] theorem block_sectionConfig (n : ℕ) (c : CoarseConfig n) (A : LogField n) :
    blockField (sectionConfig n c A)=c := block_sectionField n c _

@[fun_prop] theorem continuous_expField (n : ℕ) : Continuous (expField n) := by
  apply continuous_pi
  intro l
  exact continuous_expChart.comp (continuous_apply l)

@[fun_prop] theorem continuous_sectionConfig (n : ℕ) (c : CoarseConfig n) : Continuous (sectionConfig n c) :=
  (continuous_sectionField n c).comp (continuous_expField n)

def action (n : ℕ) (c : CoarseConfig n) (A : LogField n) : ℝ :=
  SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (sectionConfig n c A)

/-- Negative log density relative to product Euclidean volume. -/
def hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (A : LogField n) : ℝ :=
  β*action n c A-Real.log (productJacobian A)

/-- The logarithmic law retains the full Wilson weight and its exact normalizer. -/
def law (n : ℕ) (β : ℝ) (c : CoarseConfig n) : Measure (LogField n) :=
  (Measure.pi (fun _ : CoTreeLink n => logHaar)).withDensity (fun A =>
    ENNReal.ofReal (fineDensity n β (sectionConfig n c A)/coarseDensity n β c))

theorem measurePreserving_expField (n : ℕ) :
    MeasurePreserving (expField n) (Measure.pi (fun _ => logHaar)) (volume : Measure (Field n)) :=
  measurePreserving_pi_expChart (CoTreeLink n)

/-- Exponentiating the logarithmic field gives precisely the reduced Wilson law. -/
theorem map_expField_law (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    (law n β c).map (expField n)=reducedLaw n β c := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (continuous_expField n).measurable hs,law,
    withDensity_apply _ ((continuous_expField n).measurable hs),reducedLaw_eq,
    withDensity_apply _ hs]
  exact (measurePreserving_expField n).setLIntegral_comp_preimage hs
    (show Measurable (fun v : Field n => ENNReal.ofReal
      (fineDensity n β (sectionField n c v)/coarseDensity n β c)) by fun_prop)

instance law_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) : IsProbabilityMeasure (law n β c) where
  measure_univ := by
    have h := congrArg (fun μ : Measure (Field n) => μ Set.univ) (map_expField_law n β c)
    simpa only [Measure.map_apply (continuous_expField n).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ] using h

theorem exp_neg_hamiltonian {n : ℕ} (β : ℝ) (c : CoarseConfig n) {A : LogField n}
    (hA : A∈logDomain (CoTreeLink n)) :
    Real.exp (-hamiltonian n β c A)=fineDensity n β (sectionConfig n c A)*productJacobian A := by
  rw [hamiltonian,neg_sub,Real.exp_sub,Real.exp_log (productJacobian_pos hA)]
  have he : fineDensity n β (sectionConfig n c A)=Real.exp (-β*action n c A) :=
    reducedWeight_eq_exp_action n β c (expField n A)
  rw [he]
  simp only [neg_mul,Real.exp_neg,div_eq_mul_inv,mul_comm]

/-- The logarithmic Jacobian and the original conditional normalizer are explicit. -/
theorem law_eq_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    law n β c=(volume.restrict (logDomain (CoTreeLink n))).withDensity
      (fun A => ENNReal.ofReal (Real.exp (-hamiltonian n β c A)/coarseDensity n β c)) := by
  rw [law,pi_logHaar_eq,←withDensity_mul]
  · apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_ball))] with A hA
    simp only [Pi.mul_apply]
    rw [exp_neg_hamiltonian β c hA,ENNReal.ofReal_div_of_pos (coarseDensity_pos n β c),
      ENNReal.ofReal_div_of_pos (coarseDensity_pos n β c),
      ENNReal.ofReal_mul (fineDensity_pos n β (sectionConfig n c A)).le]
    rw [←mul_div_assoc,mul_comm (ENNReal.ofReal (productJacobian A))]
  · unfold productJacobian
    fun_prop
  · fun_prop

theorem integral_law (n : ℕ) (β : ℝ) (c : CoarseConfig n) (F : C(Field n,ℝ)) :
    (∫ A, F (expField n A) ∂law n β c)=∫ v,F v ∂reducedLaw n β c := by
  rw [←map_expField_law n β c]
  exact (integral_map (continuous_expField n).measurable.aemeasurable
    F.continuous.aestronglyMeasurable).symm

/-! ## The local ordered Wilson plaquette

The exponential coefficient bound controls every derivative of the four
ordered link factors. At order three this gives a Hessian perturbation
constant that involves no lattice volume.
-/

def orderedExpProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 4 → E →L[ℝ] ℍ) (x : E) : ℍ :=
  (NormedSpace.exp (L 0 x)*NormedSpace.exp (L 1 x))*
    (NormedSpace.exp (L 2 x)*NormedSpace.exp (L 3 x))

theorem contDiff_orderedExpProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 4 → E →L[ℝ] ℍ) : ContDiff ℝ ω (orderedExpProduct L) :=
  ((contDiff_quaternion_exp.comp (L 0).contDiff).mul
    (contDiff_quaternion_exp.comp (L 1).contDiff)).mul
    ((contDiff_quaternion_exp.comp (L 2).contDiff).mul
      (contDiff_quaternion_exp.comp (L 3).contDiff))

theorem norm_iteratedFDeriv_orderedExpProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 4 → E →L[ℝ] ℍ) (hL : ∀ i,‖L i‖≤1) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (orderedExpProduct L) x‖≤4^n*Real.exp (4*‖x‖) := by
  let f (i : Fin 4) := fun y => NormedSpace.exp (L i y)
  have hf i : ContDiff ℝ ω (f i) := contDiff_quaternion_exp.comp (L i).contDiff
  have he i k : ‖iteratedFDeriv ℝ k (f i) x‖≤1^k*Real.exp ‖x‖ := by
    rw [one_pow,one_mul]
    refine (norm_iteratedFDeriv_exp_comp_le (L i) (hL i) x k).trans (Real.exp_le_exp.mpr ?_)
    exact ((L i).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hL i))
  have h01 := norm_iteratedFDeriv_mul_envelope (hf 0) (hf 1) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)≤1) (Real.exp_pos ‖x‖).le (Real.exp_pos ‖x‖).le x (he 0) (he 1)
  have h23 := norm_iteratedFDeriv_mul_envelope (hf 2) (hf 3) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)≤1) (Real.exp_pos ‖x‖).le (Real.exp_pos ‖x‖).le x (he 2) (he 3)
  have h := norm_iteratedFDeriv_mul_envelope ((hf 0).mul (hf 1)) ((hf 2).mul (hf 3))
    (by norm_num : (0:ℝ)≤1+1) (by norm_num : (0:ℝ)≤1+1) (by positivity) (by positivity) x h01 h23 n
  have hx : (Real.exp ‖x‖*Real.exp ‖x‖)*(Real.exp ‖x‖*Real.exp ‖x‖)=Real.exp (4*‖x‖) := by
    simp only [←Real.exp_add]
    congr 1
    ring
  norm_num only at h
  rw [hx] at h
  exact h

abbrev PlaquetteVector := Fin 4 → Vector

def plaquetteTangent : Fin 4 → PlaquetteVector →L[ℝ] ℍ :=
  ![imaginaryL.comp (ContinuousLinearMap.proj 0),imaginaryL.comp (ContinuousLinearMap.proj 1),
    -(imaginaryL.comp (ContinuousLinearMap.proj 2)),-(imaginaryL.comp (ContinuousLinearMap.proj 3))]

theorem norm_imaginaryL_le : ‖imaginaryL‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simp only [imaginaryL_apply,norm_imaginary,one_mul]
  exact le_rfl

theorem norm_plaquetteTangent_le (i : Fin 4) : ‖plaquetteTangent i‖≤1 := by
  have hp j : ‖(ContinuousLinearMap.proj j : PlaquetteVector →L[ℝ] Vector)‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    simpa only [ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm A j
  have h j : ‖imaginaryL.comp (ContinuousLinearMap.proj j : PlaquetteVector →L[ℝ] Vector)‖≤1 := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul norm_imaginaryL_le (hp j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  fin_cases i
  · exact h 0
  · exact h 1
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    change ‖-imaginary (A 2)‖≤1*‖A‖
    rw [norm_neg,norm_imaginary,one_mul]
    exact norm_le_pi_norm A 2
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    change ‖-imaginary (A 3)‖≤1*‖A‖
    rw [norm_neg,norm_imaginary,one_mul]
    exact norm_le_pi_norm A 3

def logarithmicPlaquette (A : PlaquetteVector) : ℝ := 1-realCLM (orderedExpProduct plaquetteTangent A)

theorem contDiff_logarithmicPlaquette : ContDiff ℝ ω logarithmicPlaquette :=
  contDiff_const.sub (realCLM.contDiff.comp (contDiff_orderedExpProduct plaquetteTangent))

theorem norm_realCLM_le : ‖realCLM‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [realCLM_apply,one_mul,Real.norm_eq_abs]
  have hq : q.re^2+q.imI^2+q.imJ^2+q.imK^2=‖q‖^2 := by
    rw [pow_two (‖q‖),←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  have : q.re^2≤‖q‖^2 := by nlinarith [sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK]
  nlinarith [sq_abs q.re,abs_nonneg q.re,norm_nonneg q]

theorem norm_iteratedFDeriv_logarithmicPlaquette {n : ℕ} (hn : n≠0) (A : PlaquetteVector) :
    ‖iteratedFDeriv ℝ n logarithmicPlaquette A‖≤4^n*Real.exp (4*‖A‖) := by
  have hf := realCLM.contDiff.comp (contDiff_orderedExpProduct plaquetteTangent)
  change ‖iteratedFDeriv ℝ n ((fun _ : PlaquetteVector => (1:ℝ))-
    (realCLM ∘ orderedExpProduct plaquetteTangent)) A‖≤_
  rw [iteratedFDeriv_sub_apply contDiff_const.contDiffAt (hf.of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_of_ne hn,Pi.zero_apply,zero_sub,norm_neg]
  apply (realCLM.norm_iteratedFDeriv_comp_left (contDiff_orderedExpProduct plaquetteTangent).contDiffAt
    (by simp)).trans
  exact (mul_le_mul norm_realCLM_le
    (norm_iteratedFDeriv_orderedExpProduct plaquetteTangent norm_plaquetteTangent_le A n)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem logarithmicPlaquette_hessian_variation {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖iteratedFDeriv ℝ 2 logarithmicPlaquette A-iteratedFDeriv ℝ 2 logarithmicPlaquette 0‖≤
      64*Real.exp 4*‖A‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 logarithmicPlaquette) :=
    contDiff_logarithmicPlaquette.differentiable_iteratedFDeriv (by decide)
  have hb : ∀ B∈Metric.closedBall (0:PlaquetteVector) 1,
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 logarithmicPlaquette) B‖≤64*Real.exp 4 := by
    intro B hB
    rw [norm_fderiv_iteratedFDeriv]
    refine (norm_iteratedFDeriv_logarithmicPlaquette (by decide : 3≠0) B).trans ?_
    have hn : ‖B‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
    norm_num only
    gcongr
    linarith
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hd x) hb
    (convex_closedBall (0:PlaquetteVector) 1)
    (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
  simpa only [sub_zero] using h

theorem logarithmicPlaquette_eq (A : PlaquetteVector) :
    logarithmicPlaquette A=SU2WilsonBlockIntegration.potential
      (StrongCouplingCrossing.holonomy (fun i => expChart (A i))) := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  simp only [StrongCouplingCrossing.holonomy,quaternion_mul,quaternion_inv,quaternion_expChart]
  change 1-((NormedSpace.exp (imaginary (A 0))*NormedSpace.exp (imaginary (A 1)))*
    (NormedSpace.exp (-imaginary (A 2))*NormedSpace.exp (-imaginary (A 3)))).re=_
  have hn (q : ℍ) : NormedSpace.exp (-q)=(NormedSpace.exp q)⁻¹ :=
    NormedSpace.exp_neg_of_mem_ball ℝ (by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _)
  simp only [hn,mul_assoc]

/-! ## The identity fiber and the volume-uniform action Hessian

The rooted section is the exponential of a linear zero extension of the
co-tree field. Summing local derivative bounds uses plaquette incidence,
so the quadratic estimate uses the sum of link squares with no factor
proportional to the number of links.
-/

open StrongCouplingCrossing WilsonBlockGauge

/-- The logarithmic fine field of the identity rooted section. -/
def extendField (n : ℕ) : LogField n →L[ℝ] (Link 4 (doubleIndex n) → Vector) :=
  ContinuousLinearMap.pi (fun l => match (blockIndexEquiv 4 n).symm l with
    | Sum.inl _ => 0
    | Sum.inr j => if h : IsTree j.val then 0 else ContinuousLinearMap.proj ⟨j,h⟩)

@[simp] theorem extendField_first (n : ℕ) (A : LogField n) (l : Link 4 n) :
    extendField n A (blockEdge l 0)=0 := by
  simp only [extendField,ContinuousLinearMap.pi_apply]
  rw [←blockIndexEquiv_first,Equiv.symm_apply_apply]
  rfl

@[simp] theorem extendField_second (n : ℕ) (A : LogField n) (l : Link 4 n) :
    extendField n A (blockEdge l 1)=0 := by
  simp only [extendField,ContinuousLinearMap.pi_apply]
  rw [←blockIndexEquiv_second,Equiv.symm_apply_apply]
  rfl

@[simp] theorem extendField_unused (n : ℕ) (A : LogField n) (j : UnusedLink 4 n) :
    extendField n A j.val=if h : IsTree j.val then 0 else A ⟨j,h⟩ := by
  simp only [extendField,ContinuousLinearMap.pi_apply]
  have hj : (blockIndexEquiv 4 n).symm j.val = Sum.inr j := by
    simpa only [blockIndexEquiv_unused] using (blockIndexEquiv 4 n).symm_apply_apply (Sum.inr j)
  rw [hj]
  dsimp only
  split_ifs <;> rfl

theorem sectionConfig_identity (n : ℕ) (A : LogField n) (l : Link 4 (doubleIndex n)) :
    sectionConfig n 1 A l=expChart (extendField n A l) := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,extendField_first,expChart_zero,sectionConfig,
      sectionField,chart_first,rawJoin_first,Pi.one_apply]
  · simp only [blockIndexEquiv_second,extendField_second,expChart_zero,sectionConfig,
      sectionField,chart_second,rawJoin_first,Pi.one_apply,inv_one,one_mul]
  · simp only [blockIndexEquiv_unused,extendField_unused,sectionConfig,sectionField,chart_unused]
    split_ifs with h
    · rw [rawJoin_tree n (1,1) _ j h]
      simp
    · rw [rawJoin_cotree n (1,1) _ j h]
      rfl

theorem norm_extendField_apply_le (n : ℕ) (A : LogField n) (l : Link 4 (doubleIndex n)) :
    ‖extendField n A l‖≤‖A‖ := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · rw [blockIndexEquiv_first,extendField_first,norm_zero]
    exact norm_nonneg A
  · rw [blockIndexEquiv_second,extendField_second,norm_zero]
    exact norm_nonneg A
  · simp only [blockIndexEquiv_unused,extendField_unused]
    split_ifs
    · simpa only [norm_zero] using norm_nonneg A
    · exact norm_le_pi_norm A _

def plaquetteField (n : ℕ) (p : Plaquette 4 (doubleIndex n)) : LogField n →L[ℝ] PlaquetteVector :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj (linkAt p i)).comp (extendField n))

@[simp] theorem plaquetteField_apply (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (A : LogField n) (i : Fin 4) : plaquetteField n p A i=extendField n A (linkAt p i) := rfl

theorem norm_plaquetteField_apply_le (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (A : LogField n) :
    ‖plaquetteField n p A‖≤‖A‖ := by
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr (fun i => norm_extendField_apply_le n A _)

theorem action_identity_eq_sum (n : ℕ) (A : LogField n) :
    action n 1 A=∑ p : Plaquette 4 (doubleIndex n),logarithmicPlaquette (plaquetteField n p A) := by
  rw [action,totalAction_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [logarithmicPlaquette_eq]
  congr 2
  funext i
  exact sectionConfig_identity n A _

theorem sum_extendField_square (n : ℕ) (A : LogField n) :
    (∑ l : Link 4 (doubleIndex n),‖extendField n A l‖^2)=∑ l : CoTreeLink n,‖A l‖^2 := by
  rw [←(blockIndexEquiv 4 n).sum_comp (fun l => ‖extendField n A l‖^2)]
  simp only [Fintype.sum_sum_type,blockIndexEquiv_first,blockIndexEquiv_second,blockIndexEquiv_unused,
    extendField_first,extendField_second,extendField_unused,norm_zero,zero_pow (by decide : 2≠0),
    Finset.sum_const_zero,zero_add]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j : UnusedLink 4 n => IsTree j.val)]
  have ht : (∑ i : {j : UnusedLink 4 n // IsTree j.val},
      ‖if h : IsTree i.val.val then (0:Vector) else A ⟨i.val,h⟩‖^2)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [dite_eq_left i.property]
    simp
  have hc : (∑ i : CoTreeLink n,
      ‖if h : IsTree i.val.val then (0:Vector) else A ⟨i.val,h⟩‖^2)=∑ i : CoTreeLink n,‖A i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [dite_eq_right i.property]
  rw [ht,hc,zero_add]


/-- Squared sup norm is bounded by the sum of the coordinate squares. -/
theorem norm_square_le_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (v : ∀ i,E i) : ‖v‖^2≤∑ i,‖v i‖^2 := by
  have hs : 0≤∑ i,‖v i‖^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h : ‖v‖≤Real.sqrt (∑ i,‖v i‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    exact Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖v j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt hs,norm_nonneg v,Real.sqrt_nonneg (∑ i,‖v i‖^2)]


theorem sum_plaquetteField_square_le (n : ℕ) (h : LogField n) :
    (∑ p : Plaquette 4 (doubleIndex n),‖plaquetteField n p h‖^2)≤64*∑ l : CoTreeLink n,‖h l‖^2 := by
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n),∑ i : Fin 4,‖extendField n h (linkAt p i)‖^2 :=
      Finset.sum_le_sum (fun p _ => norm_square_le_sum (plaquetteField n p h))
    _ = ∑ i : Fin 4,∑ p : Plaquette 4 (doubleIndex n),‖extendField n h (linkAt p i)‖^2 :=
      Finset.sum_comm
    _ ≤ ∑ _i : Fin 4,(4*4:ℝ)*∑ l : Link 4 (doubleIndex n),‖extendField n h l‖^2 :=
      Finset.sum_le_sum (fun i _ => sum_linkAt_weight_le (d := 4) (n := doubleIndex n)
        (fun l => ‖extendField n h l‖^2) (fun l => sq_nonneg _) i)
    _ = _ := by rw [sum_extendField_square];simp;ring

theorem contDiff_action_identity (n : ℕ) : ContDiff ℝ ω (action n 1) := by
  rw [show action n 1=(fun A => ∑ p : Plaquette 4 (doubleIndex n),
    logarithmicPlaquette (plaquetteField n p A)) from funext (action_identity_eq_sum n)]
  exact ContDiff.sum (fun p _ => contDiff_logarithmicPlaquette.comp (plaquetteField n p).contDiff)

theorem iteratedFDeriv_action_identity (n : ℕ) (A : LogField n) (k : ℕ) :
    iteratedFDeriv ℝ k (action n 1) A=
      ∑ p : Plaquette 4 (doubleIndex n),
        (iteratedFDeriv ℝ k logarithmicPlaquette (plaquetteField n p A)).compContinuousLinearMap
          (fun _ => plaquetteField n p) := by
  rw [show action n 1=(fun B => ∑ p : Plaquette 4 (doubleIndex n),
    logarithmicPlaquette (plaquetteField n p B)) from funext (action_identity_eq_sum n)]
  rw [iteratedFDeriv_fun_sum_apply (f := fun p B => logarithmicPlaquette (plaquetteField n p B)) (fun p _ =>
    ((contDiff_logarithmicPlaquette.comp (plaquetteField n p).contDiff).of_le (by simp)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro p _
  exact (plaquetteField n p).iteratedFDeriv_comp_right contDiff_logarithmicPlaquette A (by simp)

theorem action_hessian_variation (n : ℕ) {A : LogField n} (hA : ‖A‖≤1) (h : LogField n) :
    |iteratedFDeriv ℝ 2 (action n 1) A (fun _ => h)-
      iteratedFDeriv ℝ 2 (action n 1) 0 (fun _ => h)|≤
      4096*Real.exp 4*‖A‖*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hp (p : Plaquette 4 (doubleIndex n)) :
      |iteratedFDeriv ℝ 2 logarithmicPlaquette (plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 logarithmicPlaquette 0 (fun _ => plaquetteField n p h)|≤
       (64*Real.exp 4*‖A‖)*‖plaquetteField n p h‖^2 := by
    have hn := logarithmicPlaquette_hessian_variation ((norm_plaquetteField_apply_le n p A).trans hA)
    have hv := (iteratedFDeriv ℝ 2 logarithmicPlaquette (plaquetteField n p A)-
      iteratedFDeriv ℝ 2 logarithmicPlaquette 0).le_opNorm (fun _ : Fin 2 => plaquetteField n p h)
    simp only [sub_apply,Real.norm_eq_abs,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] at hv
    refine hv.trans ?_
    gcongr
    exact hn.trans (by gcongr;exact norm_plaquetteField_apply_le n p A)
  rw [iteratedFDeriv_action_identity,iteratedFDeriv_action_identity]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n),
      |iteratedFDeriv ℝ 2 logarithmicPlaquette (plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 logarithmicPlaquette 0 (fun _ => plaquetteField n p h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (64*Real.exp 4*‖A‖)*∑ p : Plaquette 4 (doubleIndex n),‖plaquetteField n p h‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p _ => hp p)
    _ ≤ (64*Real.exp 4*‖A‖)*(64*∑ l : CoTreeLink n,‖h l‖^2) := by
      gcongr
      exact sum_plaquetteField_square_le n h
    _ = _ := by ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
