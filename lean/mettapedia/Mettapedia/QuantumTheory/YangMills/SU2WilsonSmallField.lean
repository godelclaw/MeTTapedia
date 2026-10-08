/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Probability.ConditionalProbability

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

On the identity fiber, the exact action Hessian at the origin is the Maxwell
quadratic form. A local third-derivative estimate and plaquette incidence
counting give a volume-independent perturbation bound. Including the Haar
curvature yields explicit lower and upper Hessian bounds on a fixed small
chart for sufficiently large beta. The full Hessian has interaction range
one in the fine-lattice circle sup metric.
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

/-! ## Nonlinear coercivity of the rooted action

The exact gauge energy comparison supplies the Euclidean coordinate gap.
The small logarithmic perturbation then preserves half of that gap.
-/

open Filter
open scoped Topology

theorem tendsto_div_square_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : f 0=0) (h1 : deriv f 0=0) :
    Tendsto (fun t => f t/t^2) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 f 0/2)) := by
  have ht := (Real.taylor_tendsto (n := 2) convex_univ (mem_univ 0) hf.contDiffOn)
  simp only [nhdsWithin_univ] at ht
  have he (t : ℝ) : taylorWithinEval f 2 univ 0 t=t^2*(iteratedDeriv 2 f 0/2) := by
    norm_num [taylor_within_apply,Finset.sum_range_succ,iteratedDerivWithin_univ,
      iteratedDeriv_zero,iteratedDeriv_one,h0,h1]
    ring
  simp only [he,sub_zero] at ht
  have ht' := (ht.mono_left (show (𝓝[≠] (0:ℝ))≤𝓝 0 from nhdsWithin_le_nhds)).add_const (iteratedDeriv 2 f 0/2)
  simp only [zero_add] at ht'
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t≠0 := ht
  field_simp
  ring

theorem tendsto_one_sub_cos_mul_div_square (r : ℝ) :
    Tendsto (fun t => (1-Real.cos (t*r))/t^2) (𝓝[≠] 0) (𝓝 (r^2/2)) := by
  have hf : ContDiff ℝ 2 (fun t : ℝ => 1-Real.cos (t*r)) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => 1-Real.cos (t*r)) (Real.sin (t*r)*r) t := by
    convert! (((hasDerivAt_id t).mul_const r).cos.const_sub 1) using 1
    simp only [id_eq]
    ring
  have hd' (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (t*r)*r) (Real.cos (t*r)*r^2) t := by
    convert! (((hasDerivAt_id t).mul_const r).sin.mul_const r) using 1
    simp only [id_eq]
    ring
  have hi : iteratedDeriv 2 (fun t : ℝ => 1-Real.cos (t*r)) 0=r^2 := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [show deriv (fun t : ℝ => 1-Real.cos (t*r))=(fun t => Real.sin (t*r)*r) from funext (fun t => (hd t).deriv)]
    simpa using (hd' 0).deriv
  have h := tendsto_div_square_of_contDiff hf (by simp) (by simp [(hd 0).deriv])
  rwa [hi] at h

@[simp] theorem logarithmicPlaquette_zero : logarithmicPlaquette 0=0 := by
  simp [logarithmicPlaquette,orderedExpProduct,realCLM_apply]

@[simp] theorem action_identity_zero (n : ℕ) : action n 1 0=0 := by
  rw [action_identity_eq_sum]
  simp

theorem action_nonneg (n : ℕ) (c : CoarseConfig n) (A : LogField n) : 0≤action n c A := by
  rw [action,totalAction_apply]
  exact Finset.sum_nonneg (fun p _ => (SU2WilsonBlockIntegration.potential_bounds _).1)

theorem tendsto_action_div_square (n : ℕ) (h : LogField n) :
    Tendsto (fun t : ℝ => action n 1 (t • h)/t^2) (𝓝[≠] 0)
      (𝓝 (iteratedFDeriv ℝ 2 (action n 1) 0 (fun _ => h)/2)) := by
  let L : ℝ →L[ℝ] LogField n := (ContinuousLinearMap.id ℝ ℝ).smulRight h
  have hf : ContDiff ℝ 2 ((action n 1) ∘ L) :=
    ((contDiff_action_identity n).comp L.contDiff).of_le (by simp)
  have hm : IsLocalMin ((action n 1) ∘ L) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [Function.comp_apply,map_zero,action_identity_zero] using action_nonneg n 1 (L t)
  have h0 : ((action n 1) ∘ L) 0=0 := by simp
  have hi : iteratedDeriv 2 ((action n 1) ∘ L) 0=
      iteratedFDeriv ℝ 2 (action n 1) 0 (fun _ => h) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right (contDiff_action_identity n) 0 (by simp)]
    simp [L]
  have ht := tendsto_div_square_of_contDiff hf h0 hm.deriv_eq_zero
  rw [hi] at ht
  exact ht

theorem tendsto_coordinateAction_div_square (n : ℕ) (h : LogField n) :
    Tendsto (fun t : ℝ => coordinateAction n (expField n (t • h))/t^2) (𝓝[≠] 0)
      (𝓝 ((∑ l : CoTreeLink n,‖h l‖^2)/2)) := by
  have he (t : ℝ) : coordinateAction n (expField n (t • h))=
      ∑ l : CoTreeLink n, (1 - Real.cos (t * ‖h l‖)) := by
    unfold coordinateAction expField
    apply Finset.sum_congr rfl
    intro l _
    rw [potential_expChart]
    simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    rw [show |t| * ‖h l‖=|t*‖h l‖| by rw [abs_mul,abs_of_nonneg (norm_nonneg _)],Real.cos_abs]
  simp only [he,Finset.sum_div]
  exact tendsto_finsetSum _ (fun l _ => tendsto_one_sub_cos_mul_div_square ‖h l‖)

/-- The rooted gauge energy comparison controls the Hessian in the actual
co-tree Euclidean coordinates, rather than in an orthogonal gauge quotient. -/
theorem action_hessian_zero_coercive (n : ℕ) (h : LogField n) :
    (∑ l : CoTreeLink n,‖h l‖^2)/4096≤ iteratedFDeriv ℝ 2 (action n 1) 0 (fun _ => h) := by
  have hh := (tendsto_action_div_square n h).const_mul 4096
  have hc := tendsto_coordinateAction_div_square n h
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      coordinateAction n (expField n (t • h))/t^2≤4096*(action n 1 (t • h)/t^2) := by
    apply Filter.Eventually.of_forall
    intro t
    have ht := div_le_div_of_nonneg_right (coordinateAction_le_totalAction n (expField n (t • h)))
      (sq_nonneg t)
    simpa only [mul_div_assoc,action,sectionConfig] using ht
  have hle := le_of_tendsto_of_tendsto hc hh he
  linarith

/-- An explicit identity-fiber radius, independent of lattice volume. -/
def actionRadius : ℝ := 1/(33554432*Real.exp 4)

theorem actionRadius_pos : 0<actionRadius := by unfold actionRadius;positivity

theorem actionRadius_le_one : actionRadius≤1 := by
  have he : 1≤Real.exp 4 := Real.one_le_exp (by norm_num)
  unfold actionRadius
  exact (div_le_one (by positivity)).mpr (by nlinarith)

/-- The nonlinear Wilson action remains uniformly coercive in its exact rooted logarithmic chart. -/
theorem action_hessian_coercive (n : ℕ) {A : LogField n} (hA : ‖A‖≤actionRadius) (h : LogField n) :
    (∑ l : CoTreeLink n,‖h l‖^2)/8192≤ iteratedFDeriv ℝ 2 (action n 1) A (fun _ => h) := by
  have hv := action_hessian_variation n (hA.trans actionRadius_le_one) h
  have hz := action_hessian_zero_coercive n h
  have hr : 4096*Real.exp 4*actionRadius=(1:ℝ)/8192 := by
    unfold actionRadius
    field_simp
    ring
  have hp : 4096*Real.exp 4*‖A‖*(∑ l : CoTreeLink n,‖h l‖^2)≤
      (∑ l : CoTreeLink n,‖h l‖^2)/8192 := by
    calc
      _ ≤ 4096*Real.exp 4*actionRadius*(∑ l : CoTreeLink n,‖h l‖^2) := by
        gcongr
      _ = _ := by rw [hr];ring
  have hleft := (abs_le.mp (hv.trans hp)).1
  linarith

open WilsonMaxwellBlock
open scoped Matrix.Norms.Elementwise

theorem matrix_imaginary_pauli (a : Vector) : matrix (imaginary a)=pauliTangent (fun i => a i) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU2WilsonCoordinates.matrix,imaginary,pauliTangent]

theorem hasDerivAt_expChart_line_zero (a : Vector) :
    HasDerivAt (fun t : ℝ => (expChart (t • a)).val) (pauliTangent (fun i => a i)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const a
  have hf : HasFDerivAt (fun b : Vector => (expChart b).val)
      (matrixAlgHom.toLinearMap.toContinuousLinearMap.comp imaginaryL) ((0:ℝ) • a) := by
    simpa only [zero_smul] using hasFDerivAt_expChart_zero
  have hd := hf.comp_hasDerivAt 0 hl
  convert! hd using 1
  · simp only [ContinuousLinearMap.comp_apply,imaginaryL_apply]
    exact (matrix_imaginary_pauli a).symm

/-- The rooted logarithmic Hessian has exactly the physical Wilson--Maxwell normalization. -/
theorem action_hessian_zero_eq_Maxwell (n : ℕ) (h : LogField n) :
    iteratedFDeriv ℝ 2 (action n 1) 0 (fun _ => h)=
      ∑ i : Fin 3,curlEnergy (fun l => extendField n h l i) := by
  let U : ℝ → FineConfig n := fun t => sectionConfig n 1 (t • h)
  have hzero : ∀ l,U 0 l=1 := by
    intro l
    simp [U,sectionConfig_identity]
  have hd : ∀ l,HasDerivAt (fun t => (U t l).val)
      (pauliTangent (fun i => extendField n h l i)) 0 := by
    intro l
    have he : (fun t : ℝ => (U t l).val)=
        (fun t : ℝ => (expChart (t • extendField n h l)).val) := by
      funext t
      simp [U,sectionConfig_identity,map_smul,Pi.smul_apply]
    rw [he]
    exact hasDerivAt_expChart_line_zero _
  have hm := tendsto_fineDensity_quadratic 1 U (fun l i => extendField n h l i) hzero hd
  have he (t : ℝ) : -Real.log (fineDensity n 1 (U t))=action n 1 (t • h) := by
    rw [neg_log_fineDensity,one_mul,action,totalAction_apply]
  simp only [he,one_div] at hm
  have heq := tendsto_nhds_unique (tendsto_action_div_square n h) hm
  linarith

/-- The exact rooted-coordinate quadratic action also has a uniform upper bound. -/
theorem action_hessian_zero_upper (n : ℕ) (h : LogField n) :
    iteratedFDeriv ℝ 2 (action n 1) 0 (fun _ => h)≤256*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hh := tendsto_action_div_square n h
  have hc := (tendsto_coordinateAction_div_square n h).const_mul 256
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      action n 1 (t • h)/t^2≤256*(coordinateAction n (expField n (t • h))/t^2) := by
    apply Filter.Eventually.of_forall
    intro t
    have ht := div_le_div_of_nonneg_right (totalAction_le_coordinateAction n (expField n (t • h)))
      (sq_nonneg t)
    simpa only [mul_div_assoc,action,sectionConfig] using ht
  have hle := le_of_tendsto_of_tendsto hh hc he
  linarith

theorem action_hessian_upper (n : ℕ) {A : LogField n} (hA : ‖A‖≤actionRadius) (h : LogField n) :
    iteratedFDeriv ℝ 2 (action n 1) A (fun _ => h)≤257*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hv := action_hessian_variation n (hA.trans actionRadius_le_one) h
  have hz := action_hessian_zero_upper n h
  have hr : 4096*Real.exp 4*actionRadius=(1:ℝ)/8192 := by
    unfold actionRadius
    field_simp
    ring
  have hp : 4096*Real.exp 4*‖A‖*(∑ l : CoTreeLink n,‖h l‖^2)≤
      (∑ l : CoTreeLink n,‖h l‖^2)/8192 := by
    calc
      _ ≤ 4096*Real.exp 4*actionRadius*(∑ l : CoTreeLink n,‖h l‖^2) := by gcongr
      _ = _ := by rw [hr];ring
  have hright := (abs_le.mp (hv.trans hp)).2
  have hs : 0≤∑ l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  linarith


/-! ## Finite interaction range -/

theorem extendField_support (n : ℕ) (A : LogField n) (l : Link 4 (doubleIndex n))
    (hl : extendField n A l≠0) : ∃ j : CoTreeLink n,j.val.val=l ∧ A j≠0 := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,extendField_first,ne_eq,not_true_eq_false] at hl
  · simp only [blockIndexEquiv_second,extendField_second,ne_eq,not_true_eq_false] at hl
  · simp only [blockIndexEquiv_unused,extendField_unused] at hl ⊢
    split_ifs at hl with h
    · exact False.elim (hl rfl)
    · exact ⟨⟨j,h⟩,rfl,hl⟩

theorem extendField_single_zero (n : ℕ) (j : CoTreeLink n) (v : Vector)
    {l : Link 4 (doubleIndex n)} (hl : l≠j.val.val) : extendField n (Pi.single j v) l=0 := by
  by_contra hz
  obtain ⟨k,hk,hv⟩ := extendField_support n (Pi.single j v) l hz
  have hkj : k=j := by
    by_contra hne
    exact hv (Pi.single_eq_of_ne hne _)
  subst k
  exact hl hk.symm

theorem plaquetteField_single_zero (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (j : CoTreeLink n) (v : Vector) (hj : j.val.val∉support p) :
    plaquetteField n p (Pi.single j v)=0 := by
  funext i
  apply extendField_single_zero n j v
  intro he
  apply hj
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he⟩

/-- The exact action Hessian couples only co-tree links in a common plaquette. -/
theorem action_hessian_local (n : ℕ) (A : LogField n) (j k : CoTreeLink n) (v w : Vector)
    (hjk : 1<dist j.val.val k.val.val) :
    iteratedFDeriv ℝ 2 (action n 1) A ![Pi.single j v,Pi.single k w]=0 := by
  rw [iteratedFDeriv_action_identity]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hj : j.val.val∈support p
  · have hk : k.val.val∉support p := by
      intro hk
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      obtain ⟨i',_,hi'⟩ := Finset.mem_image.mp hk
      have hd := WilsonMaxwellBlock.Spatial.dist_boundary_le p i i'
      rw [hi,hi'] at hd
      exact (not_le_of_gt hjk) hd
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    simpa using plaquetteField_single_zero n p k w hk
  · apply ContinuousMultilinearMap.map_coord_zero _ (0:Fin 2)
    simpa using plaquetteField_single_zero n p j v hj

/-! ## Coercivity of the normalized logarithmic density -/

theorem hamiltonian_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) {A : LogField n}
    (hA : ∀ l,‖A l‖<Real.pi) :
    hamiltonian n β c A=β*action n c A+∑ l : CoTreeLink n,haarPotential (A l) := by
  have hm : A∈logDomain (CoTreeLink n) := fun l hl => by
    simpa only [Metric.mem_ball,dist_zero_right] using hA l
  rw [hamiltonian,log_productJacobian hm]
  simp only [haarPotential,Finset.sum_neg_distrib]
  ring

theorem hamiltonian_locally_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) {A : LogField n}
    (hA : ∀ l,‖A l‖<Real.pi) :
    hamiltonian n β c =ᶠ[𝓝 A] (fun B => β*action n c B+∑ l : CoTreeLink n,haarPotential (B l)) := by
  have h : ∀ l : CoTreeLink n,∀ᶠ B : LogField n in 𝓝 A,‖B l‖<Real.pi := fun l =>
    (isOpen_lt (continuous_apply l).norm continuous_const).mem_nhds (hA l)
  filter_upwards [Filter.eventually_all.mpr h] with B hB
  exact hamiltonian_eq_sum n β c hB

theorem contDiffAt_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) {A : LogField n}
    (hc : ContDiffAt ℝ ω (action n c) A)
    (hA : ∀ l,‖A l‖<Real.pi) : ContDiffAt ℝ ω (hamiltonian n β c) A := by
  have hj : ContDiffAt ℝ ω (fun B : LogField n => ∑ l : CoTreeLink n,haarPotential (B l)) A :=
    ContDiffAt.sum (fun l _ => ContDiffAt.comp (g := haarPotential) (f := fun B : LogField n => B l) A (contDiffAt_haarPotential (hA l)) ((ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector).contDiff.contDiffAt))
  exact ((contDiffAt_const.mul hc).add hj).congr_of_eventuallyEq
    (hamiltonian_locally_eq_sum n β c hA)

theorem contDiffAt_hamiltonian_identity (n : ℕ) (β : ℝ) {A : LogField n}
    (hA : ∀ l,‖A l‖<Real.pi) : ContDiffAt ℝ ω (hamiltonian n β 1) A :=
  contDiffAt_hamiltonian n β 1 (contDiff_action_identity n).contDiffAt hA

theorem iteratedFDeriv_haarPotential_proj (n : ℕ) (A : LogField n) (l : CoTreeLink n) (k : ℕ)
    (hA : ‖A l‖<Real.pi) :
    iteratedFDeriv ℝ k (fun B : LogField n => haarPotential (B l)) A=
      (iteratedFDeriv ℝ k haarPotential (A l)).compContinuousLinearMap
        (fun _ => (ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector)) := by
  let L : LogField n →L[ℝ] Vector := ContinuousLinearMap.proj l
  have hs : IsOpen (Metric.ball (0:Vector) Real.pi) := Metric.isOpen_ball
  have hc : ContDiffOn ℝ ω haarPotential (Metric.ball (0:Vector) Real.pi) := by
    intro a ha
    exact (contDiffAt_haarPotential (by simpa only [Metric.mem_ball,dist_zero_right] using ha)).contDiffWithinAt
  have hp : IsOpen (L ⁻¹' Metric.ball (0:Vector) Real.pi) := hs.preimage L.continuous
  have hm : L A∈Metric.ball (0:Vector) Real.pi := by
    simpa only [L,ContinuousLinearMap.proj_apply,Metric.mem_ball,dist_zero_right] using hA
  have h := L.iteratedFDerivWithin_comp_right hc hs.uniqueDiffOn hp.uniqueDiffOn hm (by simp : (k:ℕ∞ω)≤ω)
  rw [iteratedFDerivWithin_of_isOpen k hp hm,iteratedFDerivWithin_of_isOpen k hs hm] at h
  exact h

theorem iteratedFDeriv_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (A : LogField n) (k : ℕ)
    (hc : ContDiffAt ℝ ω (action n c) A)
    (hA : ∀ l,‖A l‖<Real.pi) :
    iteratedFDeriv ℝ k (hamiltonian n β c) A=
      β • iteratedFDeriv ℝ k (action n c) A +
      ∑ l : CoTreeLink n,(iteratedFDeriv ℝ k haarPotential (A l)).compContinuousLinearMap
        (fun _ => (ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector)) := by
  have hs : ContDiffAt ℝ k (fun B : LogField n => ∑ l : CoTreeLink n,haarPotential (B l)) A :=
    ContDiffAt.sum (fun l _ => (ContDiffAt.comp (g := haarPotential) (f := fun B : LogField n => B l) A (contDiffAt_haarPotential (hA l)) ((ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector).contDiff.contDiffAt)).of_le (by simp))
  rw [((hamiltonian_locally_eq_sum n β c hA).iteratedFDeriv ℝ k).eq_of_nhds]
  change iteratedFDeriv ℝ k ((fun B : LogField n => β • action n c B)+
    (fun B : LogField n => ∑ l : CoTreeLink n,haarPotential (B l))) A=_
  rw [iteratedFDeriv_add_apply (f := fun B : LogField n => β • action n c B)
    (hc.const_smul β |>.of_le (by simp)) hs]
  rw [iteratedFDeriv_const_smul_apply' (a := β) (hc.of_le (by simp))]
  have hd (l : CoTreeLink n) : ContDiffAt ℝ k (fun B : LogField n => haarPotential (B l)) A :=
    (ContDiffAt.comp (g := haarPotential) (f := fun B : LogField n => B l) A
      (contDiffAt_haarPotential (hA l))
      ((ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector).contDiff.contDiffAt)).of_le (by simp)
  have he : iteratedFDeriv ℝ k (fun B : LogField n => ∑ l : CoTreeLink n,haarPotential (B l)) A=
      ∑ l : CoTreeLink n,iteratedFDeriv ℝ k (fun B : LogField n => haarPotential (B l)) A :=
    iteratedFDeriv_fun_sum_apply (f := fun (l : CoTreeLink n) (B : LogField n) => haarPotential (B l))
      (fun l _ => hd l)
  rw [he]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => iteratedFDeriv_haarPotential_proj n A l k (hA l))


theorem iteratedFDeriv_hamiltonian_identity (n : ℕ) (β : ℝ) (A : LogField n) (k : ℕ)
    (hA : ∀ l,‖A l‖<Real.pi) :
    iteratedFDeriv ℝ k (hamiltonian n β 1) A=
      β • iteratedFDeriv ℝ k (action n 1) A +
      ∑ l : CoTreeLink n,(iteratedFDeriv ℝ k haarPotential (A l)).compContinuousLinearMap
        (fun _ => (ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector)) :=
  iteratedFDeriv_hamiltonian n β 1 A k (contDiff_action_identity n).contDiffAt hA

theorem haar_hessian_form_bound (n : ℕ) {A : LogField n} (hA : ‖A‖≤1) (h : LogField n) :
    |∑ l : CoTreeLink n,iteratedFDeriv ℝ 2 haarPotential (A l) (fun _ => h l)|≤
      (64*Real.exp 2)*(∑ l : CoTreeLink n,‖h l‖^2) := by
  calc
    _ ≤ ∑ l : CoTreeLink n,|iteratedFDeriv ℝ 2 haarPotential (A l) (fun _ => h l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : CoTreeLink n,(64*Real.exp 2)*‖h l‖^2 := by
      apply Finset.sum_le_sum
      intro l _
      have hb := norm_haarPotential_hessian_le ((norm_le_pi_norm A l).trans hA)
      have h := (iteratedFDeriv ℝ 2 haarPotential (A l)).le_of_opNorm_le hb (fun _ : Fin 2 => h l)
      simpa only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- An explicit coupling threshold absorbing the full normalized Haar curvature. -/
def couplingThreshold : ℝ := 1048576*Real.exp 2

theorem couplingThreshold_pos : 0<couplingThreshold := by unfold couplingThreshold;positivity

/-- Coercivity of the actual negative log density, with constants fixed before volume and fields. -/
theorem hamiltonian_hessian_coercive (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤actionRadius) (h : LogField n) :
    (β/16384)*(∑ l : CoTreeLink n,‖h l‖^2)≤
      iteratedFDeriv ℝ 2 (hamiltonian n β 1) A (fun _ => h) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hc := action_hessian_coercive n hA h
  have hj := haar_hessian_form_bound n (hA.trans actionRadius_le_one) h
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans actionRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian_identity n β A 2 hd]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  have hs : 0≤∑ l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have ha := mul_le_mul_of_nonneg_left hc hβ0.le
  have hjl := (abs_le.mp hj).1
  have he : 64*Real.exp 2≤β/16384 := by unfold couplingThreshold at hβ;linarith
  have hem := mul_le_mul_of_nonneg_right he hs
  linarith

theorem hamiltonian_hessian_upper (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤actionRadius) (h : LogField n) :
    iteratedFDeriv ℝ 2 (hamiltonian n β 1) A (fun _ => h)≤
      (512*β)*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hc := action_hessian_upper n hA h
  have hj := haar_hessian_form_bound n (hA.trans actionRadius_le_one) h
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans actionRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian_identity n β A 2 hd]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  have hs : 0≤∑ l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have ha := mul_le_mul_of_nonneg_left hc hβ0.le
  have hjr := (abs_le.mp hj).2
  have he : 64*Real.exp 2≤β/16384 := by unfold couplingThreshold at hβ;linarith
  have hem := mul_le_mul_of_nonneg_right he hs
  nlinarith only [ha,hjr,hem,mul_nonneg hβ0.le hs]

/-- The normalized Haar contribution is diagonal in link coordinates. -/
theorem hamiltonian_hessian_local (n : ℕ) (β : ℝ) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) (j k : CoTreeLink n) (v w : Vector)
    (hjk : 1<dist j.val.val k.val.val) :
    iteratedFDeriv ℝ 2 (hamiltonian n β 1) A ![Pi.single j v,Pi.single k w]=0 := by
  have hn : j≠k := by intro h;subst k;norm_num at hjk
  rw [iteratedFDeriv_hamiltonian_identity n β A 2 hA]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply,
    action_hessian_local n A j k v w hjk,mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l=j
  · subst l
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    change (Pi.single k w : LogField n) j=0
    simp [hn]
  · apply ContinuousMultilinearMap.map_coord_zero _ (0:Fin 2)
    change (Pi.single j v : LogField n) l=0
    simp [hl]


/-! ## The Hessian on the Euclidean tangent space

The logarithmic chart uses a sup norm to state its radius. The quadratic
form and inverse estimates use the sum-of-squares tangent norm instead.
The coordinate map below makes this distinction explicit.
-/

abbrev Tangent (n : ℕ) := EuclideanSpace ℝ (CoTreeLink n × Fin 3)

def tangentField (n : ℕ) : Tangent n →L[ℝ] LogField n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x l => WithLp.toLp 2 (fun i => x (l,i))
    map_add' := by intro x y;ext l i;rfl
    map_smul' := by intro r x;ext l i;rfl }

@[simp] theorem tangentField_apply (n : ℕ) (x : Tangent n) (l : CoTreeLink n) (i : Fin 3) :
    tangentField n x l i=x (l,i) := rfl

theorem tangentField_norm_square (n : ℕ) (x : Tangent n) :
    (∑ l : CoTreeLink n,‖tangentField n x l‖^2)=‖x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,tangentField_apply]

theorem tangentField_basis (n : ℕ) (l : CoTreeLink n) (i : Fin 3) :
    tangentField n (EuclideanSpace.basisFun _ ℝ (l,i))=
      Pi.single l (EuclideanSpace.basisFun _ ℝ i) := by
  ext k a
  by_cases hk : k=l
  · subst k
    simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply]
  · simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,hk]

def hessianOperator (n : ℕ) (β : ℝ) (A : LogField n) : Tangent n →L[ℝ] Tangent n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (InnerProductSpace.toDual ℝ (Tangent n)).symm
      ((fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) A (tangentField n x)).comp (tangentField n))
    map_add' := by intro x y;simp only [map_add,ContinuousLinearMap.add_comp]
    map_smul' := by intro r x;simp only [map_smul,ContinuousLinearMap.smul_comp,RingHom.id_apply] }

theorem hessianOperator_inner (n : ℕ) (β : ℝ) (A : LogField n) (x y : Tangent n) :
    inner ℝ (hessianOperator n β A x) y=
      iteratedFDeriv ℝ 2 (hamiltonian n β 1) A ![tangentField n x,tangentField n y] := by
  change inner ℝ ((InnerProductSpace.toDual ℝ (Tangent n)).symm _) y=_
  rw [InnerProductSpace.toDual_symm_apply,iteratedFDeriv_two_apply]
  rfl

theorem hessianOperator_symmetric (n : ℕ) (β : ℝ) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) : (hessianOperator n β A).IsSymmetric := by
  intro x y
  change inner ℝ (hessianOperator n β A x) y=inner ℝ x (hessianOperator n β A y)
  rw [← real_inner_comm x (hessianOperator n β A y),hessianOperator_inner,hessianOperator_inner]
  exact (contDiffAt_hamiltonian_identity n β hA).isSymmSndFDerivAt_of_omega.iteratedFDeriv_cons

theorem hessianOperator_lower (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤actionRadius) (x : Tangent n) :
    (β/16384)*‖x‖^2≤ inner ℝ (hessianOperator n β A x) x := by
  rw [hessianOperator_inner]
  have he : ![tangentField n x,tangentField n x]=(fun _ : Fin 2 => tangentField n x) := by ext i;fin_cases i <;> rfl
  rw [he,← tangentField_norm_square]
  exact hamiltonian_hessian_coercive n hβ hA _

theorem hessianOperator_upper (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤actionRadius) (x : Tangent n) :
    inner ℝ (hessianOperator n β A x) x≤(512*β)*‖x‖^2 := by
  rw [hessianOperator_inner]
  have he : ![tangentField n x,tangentField n x]=(fun _ : Fin 2 => tangentField n x) := by ext i;fin_cases i <;> rfl
  rw [he,← tangentField_norm_square]
  exact hamiltonian_hessian_upper n hβ hA _

theorem hessianOperator_local (n : ℕ) (β : ℝ) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) (i j : CoTreeLink n × Fin 3)
    (hij : 1<dist i.1.val.val j.1.val.val) :
    hessianOperator n β A (EuclideanSpace.basisFun _ ℝ j) i=0 := by
  rw [← EuclideanSpace.inner_basisFun_real,hessianOperator_inner,tangentField_basis,tangentField_basis]
  exact hamiltonian_hessian_local n β A hA j.1 i.1 _ _ (by simpa only [dist_comm] using hij)

def hessianStep (n : ℕ) (β : ℝ) (A : LogField n) : Tangent n →L[ℝ] Tangent n :=
  1-(1/(512*β):ℝ) • hessianOperator n β A

theorem hessianStep_symmetric (n : ℕ) (β : ℝ) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) : (hessianStep n β A).IsSymmetric :=
  LinearMap.IsSymmetric.one.sub ((hessianOperator_symmetric n β A hA).smul rfl)

theorem norm_hessianStep_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤actionRadius) :
    ‖hessianStep n β A‖≤1-(1/8388608:ℝ) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans actionRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (hessianStep_symmetric n β A hd)]
  apply ciSup_le
  intro x
  by_cases hx : x=0
  · subst x;simp;norm_num
  have hxp : 0<‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hl := hessianOperator_lower n hβ hA x
  have hu := hessianOperator_upper n hβ hA x
  have hp : 0<512*β := by positivity
  have hQ : inner ℝ (hessianStep n β A x) x=
      ‖x‖^2-inner ℝ (hessianOperator n β A x) x/(512*β) := by
    change inner ℝ (x-(1/(512*β):ℝ) • hessianOperator n β A x) x=_
    simp only [inner_sub_left,inner_smul_left,conj_trivial,real_inner_self_eq_norm_sq,div_eq_mul_inv]
    ring
  have hnn : 0≤ inner ℝ (hessianStep n β A x) x := by
    rw [hQ]
    exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by nlinarith only [hu]))
  have hub : inner ℝ (hessianStep n β A x) x≤(1-(1/8388608:ℝ))*‖x‖^2 := by
    rw [hQ]
    have hdiv := div_le_div_of_nonneg_right hl hp.le
    have he : (β/16384)*‖x‖^2/(512*β)=‖x‖^2/8388608 := by field_simp;ring
    rw [he] at hdiv
    linarith
  change |inner ℝ (hessianStep n β A x) x/‖x‖^2|≤_
  rw [abs_of_nonneg (div_nonneg hnn hxp.le)]
  exact (div_le_iff₀ hxp).mpr hub

theorem hessianStep_local (n : ℕ) (β : ℝ) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) (i j : CoTreeLink n × Fin 3)
    (hij : 1<dist i.1.val.val j.1.val.val) :
    hessianStep n β A (EuclideanSpace.basisFun _ ℝ j) i=0 := by
  have hn : i≠j := by intro h;subst j;norm_num at hij
  change (EuclideanSpace.basisFun _ ℝ j : Tangent n) i-
    (1/(512*β))*hessianOperator n β A (EuclideanSpace.basisFun _ ℝ j) i=0
  rw [hessianOperator_local n β A hA i j hij]
  simp [EuclideanSpace.basisFun_apply,hn]


/-! ## Decay from finite propagation

The Neumann series gives an actual two-sided inverse. Powers of a range-one
operator cannot connect coordinates farther apart than the power, while
the operator norm decreases geometrically.
-/

namespace LocalInverse
open Finset
variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
abbrev Space := EuclideanSpace ℝ ι

def green (T : Space (ι := ι) →L[ℝ] Space (ι := ι)) := ∑' k : ℕ,T^k

def ratio : ℝ := 1-1/8388608

def rate : ℝ := 1/16777216

theorem ratio_nonneg : 0≤ratio := by norm_num [ratio]
theorem ratio_lt_one : ratio<1 := by norm_num [ratio]
theorem rate_pos : 0<rate := by norm_num [rate]

theorem green_mul (T : Space (ι := ι) →L[ℝ] Space (ι := ι)) (hT : ‖T‖≤ratio) :
    green T*(1-T)=1 := geom_series_mul_neg T (hT.trans_lt ratio_lt_one)

theorem mul_green (T : Space (ι := ι) →L[ℝ] Space (ι := ι)) (hT : ‖T‖≤ratio) :
    (1-T)*green T=1 := mul_neg_geom_series T (hT.trans_lt ratio_lt_one)

theorem norm_green_le (T : Space (ι := ι) →L[ℝ] Space (ι := ι)) (hT : ‖T‖≤ratio) :
    ‖green T‖≤8388608 := by
  have h := tsum_geometric_le_of_norm_lt_one T (hT.trans_lt ratio_lt_one)
  have h1 : ‖(1 : Space (ι := ι) →L[ℝ] Space (ι := ι))‖≤1 := ContinuousLinearMap.norm_id_le
  have hp : 0<1-‖T‖ := sub_pos.mpr (hT.trans_lt ratio_lt_one)
  have hi : (1-‖T‖)⁻¹≤(8388608:ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    unfold ratio at hT
    linarith
  exact h.trans (by linarith)

theorem green_eq_remainder (T : Space (ι := ι) →L[ℝ] Space (ι := ι)) (hT : ‖T‖≤ratio) (k : ℕ) :
    green T=(∑ j∈range k,T^j)+T^k*green T := by
  have h := summable_geometric_of_norm_lt_one (hT.trans_lt ratio_lt_one)
  calc
    _ = (∑ j∈range k,T^j)+∑' j : ℕ,T^(j+k) := (h.sum_add_tsum_nat_add k).symm
    _ = _ := by simp only [add_comm _ k,pow_add,h.tsum_mul_left];rfl

theorem apply_eq_sum (T : Space (ι := ι) →L[ℝ] Space (ι := ι)) (x : Space (ι := ι)) (i : ι) :
    T x i=∑ j,x j*T (EuclideanSpace.basisFun ι ℝ j) i := by
  have h := (EuclideanSpace.basisFun ι ℝ).sum_repr x
  simp only [EuclideanSpace.basisFun_repr] at h
  conv_lhs => rw [← h]
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]

theorem finitePropagation (point : ι→X) (T : Space (ι := ι) →L[ℝ] Space (ι := ι))
    (hloc : ∀ i j,1<dist (point i) (point j)→T (EuclideanSpace.basisFun ι ℝ j) i=0)
    (k : ℕ) (i j : ι) (hij : (k:ℝ)<dist (point i) (point j)) :
    (T^k) (EuclideanSpace.basisFun ι ℝ j) i=0 := by
  classical
  induction k generalizing i with
  | zero =>
    have hn : i≠j := by intro h;subst j;simp at hij
    simp [EuclideanSpace.basisFun_apply,hn]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,apply_eq_sum]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : 1<dist (point i) (point s)
    · rw [hloc i s hs,mul_zero]
    · have ht := dist_triangle (point i) (point s) (point j)
      have hsj : (k:ℝ)<dist (point s) (point j) := by push Not at hs;norm_num at hij;linarith
      rw [ih s hsj,zero_mul]

theorem green_entry_eq_remainder (point : ι→X) (T : Space (ι := ι) →L[ℝ] Space (ι := ι))
    (hT : ‖T‖≤ratio)
    (hloc : ∀ i j,1<dist (point i) (point j)→T (EuclideanSpace.basisFun ι ℝ j) i=0)
    (k : ℕ) (i j : ι) (hij : (k:ℝ)<dist (point i) (point j)) :
    green T (EuclideanSpace.basisFun ι ℝ j) i=(T^k*green T) (EuclideanSpace.basisFun ι ℝ j) i := by
  conv_lhs => rw [green_eq_remainder T hT k]
  simp only [add_apply,_root_.sum_apply,
    PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply]
  have hz : (∑ s∈range k,(T^s) (EuclideanSpace.basisFun ι ℝ j) i)=0 := by
    apply Finset.sum_eq_zero
    intro s hs
    exact finitePropagation point T hloc s i j
      ((by exact_mod_cast (mem_range.mp hs).le : (s:ℝ)≤k).trans_lt hij)
  rw [hz,zero_add]

theorem remainder_entry_le (T : Space (ι := ι) →L[ℝ] Space (ι := ι)) (hT : ‖T‖≤ratio)
    (k : ℕ) (i j : ι) :
    |(T^k*green T) (EuclideanSpace.basisFun ι ℝ j) i|≤8388608*ratio^k := by
  let : Nonempty ι := ⟨i⟩
  calc
    _ ≤ ‖(T^k*green T) (EuclideanSpace.basisFun ι ℝ j)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T^k*green T‖*‖EuclideanSpace.basisFun ι ℝ j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖T‖^k*8388608)*1 := by
      apply mul_le_mul ( (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le _ _) (norm_green_le T hT)
        (norm_nonneg _) (by positivity))) (by simp) (norm_nonneg _) (by positivity)
    _ ≤ 8388608*ratio^k := by
      have hp := pow_le_pow_left₀ (norm_nonneg T) hT k
      nlinarith

theorem ratio_pow_le_exp (k : ℕ) : ratio^k≤Real.exp (-(1/8388608:ℝ)*(k:ℝ)) := by
  have h : ratio≤Real.exp (-(1/8388608:ℝ)) := by
    have hh := Real.add_one_le_exp (-(1/8388608:ℝ))
    unfold ratio
    linarith
  have hh := pow_le_pow_left₀ ratio_nonneg h k
  simpa [← Real.exp_nat_mul,mul_comm] using hh

theorem green_entry_decay (point : ι→X) (T : Space (ι := ι) →L[ℝ] Space (ι := ι))
    (hT : ‖T‖≤ratio)
    (hloc : ∀ i j,1<dist (point i) (point j)→T (EuclideanSpace.basisFun ι ℝ j) i=0)
    (i j : ι) :
    |green T (EuclideanSpace.basisFun ι ℝ j) i|≤
      (8388608*Real.exp 1)*Real.exp (-rate*dist (point i) (point j)) := by
  have hd : 0≤dist (point i) (point j) := dist_nonneg
  by_cases hz : dist (point i) (point j)=0
  · rw [hz]
    simp only [mul_zero,Real.exp_zero,mul_one]
    have h := remainder_entry_le T hT 0 i j
    simp only [pow_zero,one_mul,mul_one] at h
    exact h.trans (by have he : 1≤Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num);linarith)
  · have hp : 0<dist (point i) (point j) := lt_of_le_of_ne hd (Ne.symm hz)
    let k : ℕ := ⌊dist (point i) (point j)/2⌋₊
    have hk : (k:ℝ)≤dist (point i) (point j)/2 := Nat.floor_le (by positivity)
    have hk' : dist (point i) (point j)/2<(k:ℝ)+1 := Nat.lt_floor_add_one _
    have hdist : (k:ℝ)<dist (point i) (point j) := by linarith
    rw [green_entry_eq_remainder point T hT hloc k i j hdist]
    calc
      _ ≤ 8388608*ratio^k := remainder_entry_le T hT k i j
      _ ≤ 8388608*Real.exp (-(1/8388608:ℝ)*(k:ℝ)) := by gcongr;exact ratio_pow_le_exp k
      _ ≤ _ := by
        rw [mul_assoc,← Real.exp_add]
        gcongr
        unfold rate
        linarith
end LocalInverse

/-! ## The actual spatial inverse-Hessian bound -/

def inverseHessian (n : ℕ) (β : ℝ) (A : LogField n) : Tangent n →L[ℝ] Tangent n :=
  (1/(512*β):ℝ) • LocalInverse.green (hessianStep n β A)

theorem hessian_mul_inverse (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤ actionRadius) :
    hessianOperator n β A*inverseHessian n β A=1 := by
  have h := LocalInverse.mul_green (hessianStep n β A) (norm_hessianStep_le n hβ hA)
  change (1-(1-(1/(512*β):ℝ) • hessianOperator n β A))*LocalInverse.green (hessianStep n β A)=1 at h
  rw [sub_sub_cancel] at h
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun T : Tangent n →L[ℝ] Tangent n => T x) h
  change (1/(512*β):ℝ) • hessianOperator n β A (LocalInverse.green (hessianStep n β A) x)=x at hx
  change hessianOperator n β A ((1/(512*β):ℝ) • LocalInverse.green (hessianStep n β A) x)=x
  rwa [map_smul]

theorem inverse_mul_hessian (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤ actionRadius) :
    inverseHessian n β A*hessianOperator n β A=1 := by
  have h := LocalInverse.green_mul (hessianStep n β A) (norm_hessianStep_le n hβ hA)
  change LocalInverse.green (hessianStep n β A)*(1-(1-(1/(512*β):ℝ) • hessianOperator n β A))=1 at h
  rw [sub_sub_cancel] at h
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun T : Tangent n →L[ℝ] Tangent n => T x) h
  change LocalInverse.green (hessianStep n β A) ((1/(512*β):ℝ) • hessianOperator n β A x)=x at hx
  change (1/(512*β):ℝ) • LocalInverse.green (hessianStep n β A) (hessianOperator n β A x)=x
  simpa only [map_smul] using hx

theorem norm_inverseHessian_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤ actionRadius) : ‖inverseHessian n β A‖≤16384/β := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have h := LocalInverse.norm_green_le (hessianStep n β A) (norm_hessianStep_le n hβ hA)
  calc
    _ ≤ |1/(512*β)| *‖LocalInverse.green (hessianStep n β A)‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ (1/(512*β))*8388608 := by rw [abs_of_pos (by positivity)];gcongr
    _ = _ := by field_simp;ring

/-- Fine-link positions retain link-direction and color multiplicities in row sums. -/
def tangentPosition (n : ℕ) (i : CoTreeLink n × Fin 3) : Link 4 (doubleIndex n) := i.1.val.val

theorem inverseHessian_entry_decay (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤ actionRadius) (i j : CoTreeLink n × Fin 3) :
    |inverseHessian n β A (EuclideanSpace.basisFun _ ℝ j) i|≤
      (16384*Real.exp 1/β)*Real.exp (-LocalInverse.rate*dist (tangentPosition n i) (tangentPosition n j)) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hd : ∀ l,‖A l‖< Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans actionRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  have h := LocalInverse.green_entry_decay (tangentPosition n) (hessianStep n β A)
    (norm_hessianStep_le n hβ hA) (fun i j hij => hessianStep_local n β A hd i j hij) i j
  change |(1/(512*β))*LocalInverse.green (hessianStep n β A) (EuclideanSpace.basisFun _ ℝ j) i|≤_
  rw [abs_mul,abs_of_pos (by positivity : 0<1/(512*β))]
  calc
    _ ≤ (1/(512*β))*((8388608*Real.exp 1)*
        Real.exp (-LocalInverse.rate*dist (tangentPosition n i) (tangentPosition n j))) := by gcongr
    _ = _ := by field_simp;ring

theorem sum_exp_tangent_dist_le (n : ℕ) {a : ℝ} (ha : 0< a) (i : CoTreeLink n × Fin 3) :
    (∑ j : CoTreeLink n × Fin 3,Real.exp (-a*dist (tangentPosition n i) (tangentPosition n j)))≤
      3*exponentialVolumeBound 4 a := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [tangentPosition,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (sum_exp_dist_le (by norm_num : 0<4) ha i.1.val.val)
  exact Finset.sum_le_sum_of_injOn (fun j : CoTreeLink n => j.val.val)
    (fun j _ k _ h => Subtype.ext (Subtype.ext h)) (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => (Real.exp_pos _).le)

/-- The positive spatial rate is fixed before volume and coupling. -/
def inverseWeightRate : ℝ := LocalInverse.rate/2

def inverseRowConstant : ℝ := 49152*Real.exp 1*exponentialVolumeBound 4 inverseWeightRate

theorem inverseWeightRate_pos : 0< inverseWeightRate := by
  unfold inverseWeightRate
  exact div_pos LocalInverse.rate_pos (by norm_num)

theorem inverseRowConstant_pos : 0< inverseRowConstant := by
  have he : Real.exp (-(inverseWeightRate/4))<1 := Real.exp_lt_one_iff.mpr (by have := inverseWeightRate_pos;linarith)
  unfold inverseRowConstant exponentialVolumeBound
  positivity

/-- A spatially weighted inverse-Hessian row bound for the actual nonlinear Wilson law. -/
theorem inverseHessian_weighted_row (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤ actionRadius) (i : CoTreeLink n × Fin 3) :
    (∑ j : CoTreeLink n × Fin 3,
      Real.exp (inverseWeightRate*dist (tangentPosition n i) (tangentPosition n j))*
      |inverseHessian n β A (EuclideanSpace.basisFun _ ℝ j) i|)≤ inverseRowConstant/β := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  calc
    _ ≤ ∑ j : CoTreeLink n × Fin 3,
        Real.exp (inverseWeightRate*dist (tangentPosition n i) (tangentPosition n j))*
        ((16384*Real.exp 1/β)*Real.exp (-LocalInverse.rate*dist (tangentPosition n i) (tangentPosition n j))) := by
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (inverseHessian_entry_decay n hβ hA i j) (Real.exp_pos _).le)
    _ = (16384*Real.exp 1/β)*∑ j : CoTreeLink n × Fin 3,
        Real.exp (-inverseWeightRate*dist (tangentPosition n i) (tangentPosition n j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      unfold inverseWeightRate
      ring
    _ ≤ (16384*Real.exp 1/β)*(3*exponentialVolumeBound 4 inverseWeightRate) := by
      apply mul_le_mul_of_nonneg_left (sum_exp_tangent_dist_le n inverseWeightRate_pos i) (by positivity)
    _ = _ := by unfold inverseRowConstant;ring


/-! ## The identity center and exact small-field conditioning -/

theorem action_ge_coordinate_square (n : ℕ) {A : LogField n} (hA : ∀ l,‖A l‖<Real.pi) :
    (∑ l : CoTreeLink n,‖A l‖^2)/32768≤action n 1 A := by
  have hp (l : CoTreeLink n) : ‖A l‖^2≤8*SU2WilsonBlockIntegration.potential (expChart (A l)) := by
    have h := norm_logChart_sq_le_potential (expChart (A l))
    rwa [logChart_expChart (hA l)] at h
  have hs := Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (CoTreeLink n))) => hp l)
  have hc := coordinateAction_le_totalAction n (expField n A)
  change coordinateAction n (expField n A)≤4096*action n 1 A at hc
  have he : (∑ l : CoTreeLink n,8*SU2WilsonBlockIntegration.potential (expChart (A l)))=
      8*coordinateAction n (expField n A) := by rw [← Finset.mul_sum];rfl
  rw [he] at hs
  linarith

/-- The identity fiber has its center at zero for the actual normalized Haar Hamiltonian. -/
theorem hamiltonian_quadratic_growth (n : ℕ) {β : ℝ} (hβ : 0≤β)
    {A : LogField n} (hA : ∀ l,‖A l‖<Real.pi) :
    hamiltonian n β 1 0+(β/32768)*(∑ l : CoTreeLink n,‖A l‖^2)≤hamiltonian n β 1 A := by
  rw [hamiltonian_eq_sum n β 1 (by intro l;simpa using Real.pi_pos),hamiltonian_eq_sum n β 1 hA]
  simp only [action_identity_zero,mul_zero,zero_add,Pi.zero_apply]
  have hs := Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (CoTreeLink n))) => haarPotential_minimum (hA l))
  have hc := mul_le_mul_of_nonneg_left (action_ge_coordinate_square n hA) hβ
  linarith

theorem hamiltonian_minimum_unique (n : ℕ) {β : ℝ} (hβ : 0<β)
    {A : LogField n} (hA : ∀ l,‖A l‖<Real.pi) :
    hamiltonian n β 1 A=hamiltonian n β 1 0 ↔ A=0 := by
  constructor
  · intro he
    have h := hamiltonian_quadratic_growth n hβ.le hA
    rw [he] at h
    have hs : (∑ l : CoTreeLink n,‖A l‖^2)≤0 := by nlinarith
    funext l
    have hl : ‖A l‖^2≤∑ k : CoTreeLink n,‖A k‖^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖A k‖) (Finset.mem_univ l)
    have hz : ‖A l‖=0 := by nlinarith [norm_nonneg (A l)]
    exact norm_eq_zero.mp hz
  · rintro rfl;rfl

theorem hamiltonian_isLocalMin_zero (n : ℕ) {β : ℝ} (hβ : 0≤β) :
    IsLocalMin (hamiltonian n β 1) 0 := by
  have hd : ∀ l : CoTreeLink n,∀ᶠ A : LogField n in 𝓝 0,‖A l‖<Real.pi := fun l =>
    (isOpen_lt (continuous_apply l).norm continuous_const).mem_nhds (by simpa using Real.pi_pos)
  filter_upwards [Filter.eventually_all.mpr hd] with A hA
  have h := hamiltonian_quadratic_growth n hβ hA
  have hs : 0≤(β/32768)*(∑ l : CoTreeLink n,‖A l‖^2) := by positivity
  linarith

theorem hamiltonian_fderiv_zero (n : ℕ) {β : ℝ} (hβ : 0≤β) :
    fderiv ℝ (hamiltonian n β 1) 0=0 := (hamiltonian_isLocalMin_zero n hβ).fderiv_eq_zero

@[fun_prop] theorem continuous_action (n : ℕ) (c : CoarseConfig n) : Continuous (action n c) :=
  (totalAction (doubleIndex n)).continuous.comp (continuous_sectionConfig n c)

@[fun_prop] theorem measurable_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    Measurable (hamiltonian n β c) := by
  have hj : Continuous (fun A : LogField n => productJacobian A) := by
    unfold productJacobian
    fun_prop
  exact ((continuous_const.mul (continuous_action n c)).measurable.sub (Real.measurable_log.comp hj.measurable))

theorem ball_subset_logDomain (n : ℕ) {r : ℝ} (hr : r≤Real.pi) :
    Metric.ball (0 : LogField n) r⊆logDomain (CoTreeLink n) := by
  intro A hA l _
  simp only [Metric.mem_ball,dist_zero_right] at hA ⊢
  exact ((norm_le_pi_norm A l).trans_lt hA).trans_le hr

theorem law_ball_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    0<law n β c (Metric.ball 0 r) := by
  have hac : (volume.restrict (logDomain (CoTreeLink n)))≪law n β c := by
    rw [law_eq_hamiltonian]
    apply withDensity_absolutelyContinuous'
    · exact (Measurable.ennreal_ofReal (((measurable_hamiltonian n β c).neg.exp).div_const _)).aemeasurable
    · apply ae_of_all
      intro A
      exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos (Real.exp_pos _) (coarseDensity_pos n β c))
  have hv : (volume.restrict (logDomain (CoTreeLink n))) (Metric.ball (0:LogField n) r)≠0 := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,Set.inter_eq_left.mpr (ball_subset_logDomain n hrπ)]
    exact (Metric.measure_ball_pos volume 0 hr).ne'
  exact pos_iff_ne_zero.mpr (fun hz => hv (hac hz))

/-- Exact conditioning of the original logarithmic Wilson probability law. -/
def smallFieldLaw (n : ℕ) (β : ℝ) (r : ℝ) : Measure (LogField n) :=
  ProbabilityTheory.cond (law n β 1) (Metric.ball 0 r)

theorem smallFieldLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    IsProbabilityMeasure (smallFieldLaw n β r) :=
  ProbabilityTheory.cond_isProbabilityMeasure (law_ball_pos n β 1 hr hrπ).ne'

theorem smallFieldLaw_ae_ball (n : ℕ) (β r : ℝ) :
    ∀ᵐ A ∂smallFieldLaw n β r,‖A‖<r := by
  exact ProbabilityTheory.ae_cond_of_forall_mem Metric.isOpen_ball.measurableSet
    (fun A hA => by simpa only [Metric.mem_ball,dist_zero_right] using hA)


/-- The chart-restricted partition function with respect to Euclidean volume. -/
def smallNormalizer (n : ℕ) (β r : ℝ) : ℝ :=
  ∫ A in Metric.ball (0 : LogField n) r,Real.exp (-hamiltonian n β 1 A)

theorem exp_neg_hamiltonian_integrableOn (n : ℕ) (β : ℝ) {r : ℝ} (hrπ : r≤Real.pi) :
    IntegrableOn (fun A : LogField n => Real.exp (-hamiltonian n β 1 A)) (Metric.ball 0 r) := by
  have hw : Continuous (fun A : LogField n => fineDensity n β (sectionConfig n 1 A)*productJacobian A) := by
    unfold productJacobian
    fun_prop
  have hi : IntegrableOn (fun A : LogField n => fineDensity n β (sectionConfig n 1 A)*productJacobian A)
      (Metric.closedBall 0 r) (volume : Measure (LogField n)) :=
    hw.continuousOn.integrableOn_compact (isCompact_closedBall (0 : LogField n) r)
  apply (hi.mono_set Metric.ball_subset_closedBall).congr
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with A hA
  exact (exp_neg_hamiltonian β 1 (ball_subset_logDomain n hrπ hA)).symm

theorem smallNormalizer_pos (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    0<smallNormalizer n β r := by
  unfold smallNormalizer
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun A => (Real.exp_pos _).le))
    (exp_neg_hamiltonian_integrableOn n β hrπ)]
  have hs : Function.support (fun A : LogField n => Real.exp (-hamiltonian n β 1 A))=Set.univ := by
    ext A
    simp only [Function.mem_support,Set.mem_univ]
    exact iff_true_intro (Real.exp_pos _).ne'
  rw [hs,Set.univ_inter]
  exact Metric.measure_ball_pos volume 0 hr

theorem law_ball_eq_normalizer (n : ℕ) (β : ℝ) {r : ℝ} (hrπ : r≤Real.pi) :
    law n β 1 (Metric.ball 0 r)=ENNReal.ofReal (smallNormalizer n β r/coarseDensity n β 1) := by
  rw [law_eq_hamiltonian,withDensity_apply _ Metric.isOpen_ball.measurableSet,
    Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr (ball_subset_logDomain n hrπ)]
  rw [←ofReal_integral_eq_lintegral_ofReal ((exp_neg_hamiltonian_integrableOn n β hrπ).div_const _)
    (ae_of_all _ (fun A => (div_pos (Real.exp_pos _) (coarseDensity_pos n β 1)).le))]
  rw [integral_div]
  rfl

theorem smallFieldLaw_eq_hamiltonian (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    smallFieldLaw n β r=(volume.restrict (Metric.ball (0 : LogField n) r)).withDensity
      (fun A => ENNReal.ofReal (Real.exp (-hamiltonian n β 1 A)/smallNormalizer n β r)) := by
  rw [smallFieldLaw,ProbabilityTheory.cond,law_ball_eq_normalizer n β hrπ,law_eq_hamiltonian,
    restrict_withDensity Metric.isOpen_ball.measurableSet,
    Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr (ball_subset_logDomain n hrπ)]
  rw [← withDensity_smul _ (by fun_prop)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro A
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [←ENNReal.ofReal_inv_of_pos (div_pos (smallNormalizer_pos n β hr hrπ) (coarseDensity_pos n β 1)),
    ←ENNReal.ofReal_mul (inv_nonneg.mpr (div_nonneg (smallNormalizer_pos n β hr hrπ).le (coarseDensity_pos n β 1).le))]
  congr 1
  field_simp [(coarseDensity_pos n β 1).ne',(smallNormalizer_pos n β hr hrπ).ne']


/-! ## Small retained logarithmic backgrounds

The retained configuration is the exponential of each coarse link logarithm.
The hypothesis on these logarithms is a fixed-gauge link condition; it is
stronger than a condition only on the coarse plaquette holonomies.
-/

abbrev Background (n : ℕ) := Link 4 n → Vector

def backgroundConfig (n : ℕ) (B : Background n) : CoarseConfig n := fun l => expChart (B l)

def backgroundField (n : ℕ) : Background n →L[ℝ] (Link 4 (doubleIndex n) → Vector) :=
  ContinuousLinearMap.pi (fun l => match (blockIndexEquiv 4 n).symm l with
    | Sum.inl (Sum.inr j) => ContinuousLinearMap.proj j
    | _ => 0)

@[simp] theorem backgroundField_first (n : ℕ) (B : Background n) (l : Link 4 n) :
    backgroundField n B (blockEdge l 0)=0 := by
  simp only [backgroundField,ContinuousLinearMap.pi_apply]
  rw [←blockIndexEquiv_first,Equiv.symm_apply_apply]
  rfl

@[simp] theorem backgroundField_second (n : ℕ) (B : Background n) (l : Link 4 n) :
    backgroundField n B (blockEdge l 1)=B l := by
  simp only [backgroundField,ContinuousLinearMap.pi_apply]
  rw [←blockIndexEquiv_second,Equiv.symm_apply_apply]
  rfl

@[simp] theorem backgroundField_unused (n : ℕ) (B : Background n) (j : UnusedLink 4 n) :
    backgroundField n B j.val=0 := by
  have hj : (blockIndexEquiv 4 n).symm j.val=Sum.inr j := by
    simpa only [blockIndexEquiv_unused] using (blockIndexEquiv 4 n).symm_apply_apply (Sum.inr j)
  simp only [backgroundField,ContinuousLinearMap.pi_apply,hj]
  rfl

theorem sectionConfig_background (n : ℕ) (B : Background n) (A : LogField n) (l : Link 4 (doubleIndex n)) :
    sectionConfig n (backgroundConfig n B) A l=expChart (backgroundField n B l+extendField n A l) := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,backgroundField_first,extendField_first,zero_add,expChart_zero,sectionConfig,
      sectionField,chart_first,rawJoin_first,Pi.one_apply]
  · simp only [blockIndexEquiv_second,backgroundField_second,extendField_second,add_zero,sectionConfig,
      sectionField,chart_second,rawJoin_first,Pi.one_apply,inv_one,one_mul,backgroundConfig]
  · simp only [blockIndexEquiv_unused,backgroundField_unused,zero_add,extendField_unused,sectionConfig,sectionField,chart_unused]
    split_ifs with h
    · rw [rawJoin_tree n (1,1) _ j h]
      simp
    · rw [rawJoin_cotree n (1,1) _ j h]
      rfl

theorem norm_backgroundField_apply_le (n : ℕ) (B : Background n) (l : Link 4 (doubleIndex n)) :
    ‖backgroundField n B l‖≤‖B‖ := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · rw [blockIndexEquiv_first,backgroundField_first,norm_zero];exact norm_nonneg _
  · rw [blockIndexEquiv_second,backgroundField_second];exact norm_le_pi_norm B i
  · rw [blockIndexEquiv_unused,backgroundField_unused,norm_zero];exact norm_nonneg _

def backgroundPlaquette (n : ℕ) (B : Background n) (p : Plaquette 4 (doubleIndex n)) : PlaquetteVector :=
  fun i => backgroundField n B (linkAt p i)

theorem norm_backgroundPlaquette_le (n : ℕ) (B : Background n) (p : Plaquette 4 (doubleIndex n)) :
    ‖backgroundPlaquette n B p‖≤‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr (fun _ => norm_backgroundField_apply_le n B _)

theorem action_background_eq_sum (n : ℕ) (B : Background n) (A : LogField n) :
    action n (backgroundConfig n B) A=
      ∑ p : Plaquette 4 (doubleIndex n),logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A) := by
  rw [action,totalAction_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [logarithmicPlaquette_eq]
  congr 2
  funext i
  exact sectionConfig_background n B A _

theorem contDiff_action_background (n : ℕ) (B : Background n) :
    ContDiff ℝ ω (action n (backgroundConfig n B)) := by
  rw [show action n (backgroundConfig n B)=(fun A => ∑ p : Plaquette 4 (doubleIndex n),
    logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)) from funext (action_background_eq_sum n B)]
  exact ContDiff.sum (fun p _ => contDiff_logarithmicPlaquette.comp (contDiff_const.add (plaquetteField n p).contDiff))

theorem iteratedFDeriv_action_background (n : ℕ) (B : Background n) (A : LogField n) (k : ℕ) :
    iteratedFDeriv ℝ k (action n (backgroundConfig n B)) A=
      ∑ p : Plaquette 4 (doubleIndex n),
        (iteratedFDeriv ℝ k logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)).compContinuousLinearMap
          (fun _ => plaquetteField n p) := by
  rw [show action n (backgroundConfig n B)=(fun A => ∑ p : Plaquette 4 (doubleIndex n),
    logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)) from funext (action_background_eq_sum n B)]
  have he : iteratedFDeriv ℝ k (fun A : LogField n => ∑ p : Plaquette 4 (doubleIndex n),
      logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)) A=
      ∑ p : Plaquette 4 (doubleIndex n),iteratedFDeriv ℝ k
        (fun A : LogField n => logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)) A :=
    iteratedFDeriv_fun_sum_apply (f := fun p A => logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A))
      (fun p _ => ((contDiff_logarithmicPlaquette.comp (contDiff_const.add (plaquetteField n p).contDiff)).of_le (by simp)).contDiffAt)
  rw [he]
  apply Finset.sum_congr rfl
  intro p _
  have hc : ContDiff ℝ ω (fun a : PlaquetteVector => logarithmicPlaquette (backgroundPlaquette n B p+a)) :=
    contDiff_logarithmicPlaquette.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ k ((fun a : PlaquetteVector => logarithmicPlaquette (backgroundPlaquette n B p+a)) ∘ plaquetteField n p) A=_
  rw [(plaquetteField n p).iteratedFDeriv_comp_right hc A (by simp),iteratedFDeriv_comp_add_left]

theorem action_background_hessian_variation (n : ℕ) (B : Background n) {A : LogField n}
    (hAB : ‖A‖+‖B‖≤1) (h : LogField n) :
    |iteratedFDeriv ℝ 2 (action n (backgroundConfig n B)) A (fun _ => h)-
      iteratedFDeriv ℝ 2 (action n 1) 0 (fun _ => h)|≤
      4096*Real.exp 4*(‖A‖+‖B‖)*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hp (p : Plaquette 4 (doubleIndex n)) :
      |iteratedFDeriv ℝ 2 logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 logarithmicPlaquette 0 (fun _ => plaquetteField n p h)|≤
       (64*Real.exp 4*(‖A‖+‖B‖))*‖plaquetteField n p h‖^2 := by
    have hb : ‖backgroundPlaquette n B p+plaquetteField n p A‖≤‖A‖+‖B‖ := by
      have h := (norm_add_le (backgroundPlaquette n B p) (plaquetteField n p A)).trans
        (add_le_add (norm_backgroundPlaquette_le n B p) (norm_plaquetteField_apply_le n p A))
      simpa only [add_comm] using h
    have hn := logarithmicPlaquette_hessian_variation (hb.trans hAB)
    have hv := (iteratedFDeriv ℝ 2 logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)-
      iteratedFDeriv ℝ 2 logarithmicPlaquette 0).le_opNorm (fun _ : Fin 2 => plaquetteField n p h)
    simp only [sub_apply,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
    refine hv.trans ?_
    gcongr
    exact hn.trans (by gcongr)
  rw [iteratedFDeriv_action_background,iteratedFDeriv_action_identity]
  simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n),
      |iteratedFDeriv ℝ 2 logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 logarithmicPlaquette 0 (fun _ => plaquetteField n p h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (64*Real.exp 4*(‖A‖+‖B‖))*∑ p : Plaquette 4 (doubleIndex n),‖plaquetteField n p h‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p _ => hp p)
    _ ≤ (64*Real.exp 4*(‖A‖+‖B‖))*(64*∑ l : CoTreeLink n,‖h l‖^2) := by
      gcongr
      exact sum_plaquetteField_square_le n h
    _ = _ := by ring

theorem action_background_hessian_coercive (n : ℕ) (B : Background n) {A : LogField n}
    (hAB : ‖A‖+‖B‖≤actionRadius) (h : LogField n) :
    (∑ l : CoTreeLink n,‖h l‖^2)/8192≤ iteratedFDeriv ℝ 2 (action n (backgroundConfig n B)) A (fun _ => h) := by
  have hv := action_background_hessian_variation n B (hAB.trans actionRadius_le_one) h
  have hz := action_hessian_zero_coercive n h
  have hr : 4096*Real.exp 4*actionRadius=(1:ℝ)/8192 := by unfold actionRadius;field_simp;ring
  have hp : 4096*Real.exp 4*(‖A‖+‖B‖)*(∑ l : CoTreeLink n,‖h l‖^2)≤
      (∑ l : CoTreeLink n,‖h l‖^2)/8192 := by
    calc
      _ ≤ 4096*Real.exp 4*actionRadius*(∑ l : CoTreeLink n,‖h l‖^2) := by gcongr
      _ = _ := by rw [hr];ring
  have hl := (abs_le.mp (hv.trans hp)).1
  linarith

theorem action_background_hessian_upper (n : ℕ) (B : Background n) {A : LogField n} (hA : ‖A‖+‖B‖≤actionRadius) (h : LogField n) :
    iteratedFDeriv ℝ 2 (action n (backgroundConfig n B)) A (fun _ => h)≤257*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hv := action_background_hessian_variation n B (hA.trans actionRadius_le_one) h
  have hz := action_hessian_zero_upper n h
  have hr : 4096*Real.exp 4*actionRadius=(1:ℝ)/8192 := by
    unfold actionRadius
    field_simp
    ring
  have hp : 4096*Real.exp 4*(‖A‖+‖B‖)*(∑ l : CoTreeLink n,‖h l‖^2)≤
      (∑ l : CoTreeLink n,‖h l‖^2)/8192 := by
    calc
      _ ≤ 4096*Real.exp 4*actionRadius*(∑ l : CoTreeLink n,‖h l‖^2) := by gcongr
      _ = _ := by rw [hr];ring
  have hright := (abs_le.mp (hv.trans hp)).2
  have hs : 0≤∑ l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  linarith


theorem action_background_hessian_local (n : ℕ) (B : Background n) (A : LogField n) (j k : CoTreeLink n) (v w : Vector)
    (hjk : 1<dist j.val.val k.val.val) :
    iteratedFDeriv ℝ 2 (action n (backgroundConfig n B)) A ![Pi.single j v,Pi.single k w]=0 := by
  rw [iteratedFDeriv_action_background]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hj : j.val.val∈support p
  · have hk : k.val.val∉support p := by
      intro hk
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      obtain ⟨i',_,hi'⟩ := Finset.mem_image.mp hk
      have hd := WilsonMaxwellBlock.Spatial.dist_boundary_le p i i'
      rw [hi,hi'] at hd
      exact (not_le_of_gt hjk) hd
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    simpa using plaquetteField_single_zero n p k w hk
  · apply ContinuousMultilinearMap.map_coord_zero _ (0:Fin 2)
    simpa using plaquetteField_single_zero n p j v hj

theorem contDiffAt_hamiltonian_background (n : ℕ) (β : ℝ) (B : Background n) {A : LogField n}
    (hA : ∀ l,‖A l‖<Real.pi) : ContDiffAt ℝ ω (hamiltonian n β (backgroundConfig n B)) A :=
  contDiffAt_hamiltonian n β (backgroundConfig n B) (contDiff_action_background n B).contDiffAt hA

theorem iteratedFDeriv_hamiltonian_background (n : ℕ) (β : ℝ) (B : Background n) (A : LogField n) (k : ℕ)
    (hA : ∀ l,‖A l‖<Real.pi) :
    iteratedFDeriv ℝ k (hamiltonian n β (backgroundConfig n B)) A=
      β • iteratedFDeriv ℝ k (action n (backgroundConfig n B)) A +
      ∑ l : CoTreeLink n,(iteratedFDeriv ℝ k haarPotential (A l)).compContinuousLinearMap
        (fun _ => (ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector)) :=
  iteratedFDeriv_hamiltonian n β (backgroundConfig n B) A k (contDiff_action_background n B).contDiffAt hA

theorem hamiltonian_background_hessian_coercive (n : ℕ) (B : Background n) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hAB : ‖A‖+‖B‖≤actionRadius) (h : LogField n) :
    (β/16384)*(∑ l : CoTreeLink n,‖h l‖^2)≤
      iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => h) := by
  have hA : ‖A‖≤actionRadius := (le_add_of_nonneg_right (norm_nonneg B)).trans hAB
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hc := action_background_hessian_coercive n B hAB h
  have hj := haar_hessian_form_bound n (hA.trans actionRadius_le_one) h
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans actionRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian_background n β B A 2 hd]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  have hs : 0≤∑ l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have ha := mul_le_mul_of_nonneg_left hc hβ0.le
  have hjl := (abs_le.mp hj).1
  have he : 64*Real.exp 2≤β/16384 := by unfold couplingThreshold at hβ;linarith
  have hem := mul_le_mul_of_nonneg_right he hs
  linarith

theorem hamiltonian_background_hessian_upper (n : ℕ) (B : Background n) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hAB : ‖A‖+‖B‖≤actionRadius) (h : LogField n) :
    iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => h)≤
      (512*β)*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hA : ‖A‖≤actionRadius := (le_add_of_nonneg_right (norm_nonneg B)).trans hAB
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hc := action_background_hessian_upper n B hAB h
  have hj := haar_hessian_form_bound n (hA.trans actionRadius_le_one) h
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans actionRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian_background n β B A 2 hd]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  have hs : 0≤∑ l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have ha := mul_le_mul_of_nonneg_left hc hβ0.le
  have hjr := (abs_le.mp hj).2
  have he : 64*Real.exp 2≤β/16384 := by unfold couplingThreshold at hβ;linarith
  have hem := mul_le_mul_of_nonneg_right he hs
  nlinarith only [ha,hjr,hem,mul_nonneg hβ0.le hs]

theorem hamiltonian_background_hessian_local (n : ℕ) (B : Background n) (β : ℝ) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) (j k : CoTreeLink n) (v w : Vector)
    (hjk : 1<dist j.val.val k.val.val) :
    iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A ![Pi.single j v,Pi.single k w]=0 := by
  have hn : j≠k := by intro h;subst k;norm_num at hjk
  rw [iteratedFDeriv_hamiltonian_background n β B A 2 hA]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply,
    action_background_hessian_local n B A j k v w hjk,mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l=j
  · subst l
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    change (Pi.single k w : LogField n) j=0
    simp [hn]
  · apply ContinuousMultilinearMap.map_coord_zero _ (0:Fin 2)
    change (Pi.single j v : LogField n) l=0
    simp [hl]




end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
