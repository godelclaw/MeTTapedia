/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.LogConcave
import Mettapedia.ProbabilityTheory.ConditionalMoments
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
import Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
import Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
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
one in the fine-lattice circle sup metric. Its inverse has an exponentially
weighted row bound independent of volume.

Small retained-link logarithms preserve these Hessian bounds. A fixed
preconditioner constructs an interior center with explicit, volume-independent
chart and background radii. Taylor integration proves that this center is the
unique minimum on the chart; the implicit function theorem gives a local real
analytic branch. A dimension-independent variance inequality controls the
actual ball-conditioned law, with an explicit Euclidean gradient majorant and
the full Haar Hamiltonian. Eight-colour approximate tensorization and exact
conditional factorization give a volume-independent heat-bath contraction,
also for admissible frozen exteriors. SU2WilsonSmallFieldSpatial combines
these results with locality to prove spatial covariance decay. The same local estimates extend to arbitrary retained links when the
reference plaquettes touching the integrated region have small curvature;
the variance budgets retain their shifted means. A uniform complex
analytic radius remains separate. A local third-order
Haar bound and plaquette incidence also give an explicit centered cubic
remainder and quadratic domination for this same Hamiltonian.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open scoped BigOperators ENNReal Classical Quaternion ContDiff
open MeasureTheory Set
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
open SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonDyadicGeometry
open Mettapedia.ProbabilityTheory.LogConcave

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
  have he : orderedExpProduct L=orderedExpInterleave L (fun _ => 1) := by
    funext y
    simp only [orderedExpProduct,orderedExpInterleave,quaternion_one,mul_one]
  rw [he]
  exact norm_iteratedFDeriv_orderedExpInterleave L hL (fun _ => 1) x n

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
  refine congrArg SU2WilsonBlockIntegration.potential (congrArg StrongCouplingCrossing.holonomy ?_)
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
    [∀ i, NormedAddCommGroup (E i)] (v : ∀ i,E i) : ‖v‖^2≤∑ i,‖v i‖^2 :=
  pi_norm_sq_le_sum_sq v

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
  simpa only [Function.comp_def,ContinuousLinearMap.proj_apply] using
    iteratedFDeriv_haarPotential_comp (ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector) A k hA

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

/-- Uniform Euclidean operator bound for the actual Wilson--Haar Hessian. -/
theorem norm_hessianOperator_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤actionRadius) : ‖hessianOperator n β A‖≤512*β := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans actionRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (hessianOperator_symmetric n β A hd)]
  apply ciSup_le
  intro x
  by_cases hx : x=0
  · subst x
    simp
    positivity
  have hxp : 0<‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hl := hessianOperator_lower n hβ hA x
  have hu := hessianOperator_upper n hβ hA x
  have hnn : 0 ≤ inner ℝ (hessianOperator n β A x) x := (by positivity : 0≤(β/16384)*‖x‖^2).trans hl
  change |inner ℝ (hessianOperator n β A x) x/‖x‖^2|≤_
  rw [abs_of_nonneg (div_nonneg hnn hxp.le)]
  exact (div_le_iff₀ hxp).mpr hu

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

lemma sum_exp_coTree_dist_le (n : ℕ) {a : ℝ} (ha : 0<a) (j : CoTreeLink n) :
    (∑k : CoTreeLink n,Real.exp (-a*dist j.val.val k.val.val))≤exponentialVolumeBound 4 a := by
  apply le_trans _ (sum_exp_dist_le (by norm_num : 0<4) ha j.val.val)
  exact Finset.sum_le_sum_of_injOn (fun k : CoTreeLink n => k.val.val)
    (fun k _ l _ h => Subtype.ext (Subtype.ext h)) (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => (Real.exp_pos _).le)

theorem sum_exp_tangent_dist_le (n : ℕ) {a : ℝ} (ha : 0< a) (i : CoTreeLink n × Fin 3) :
    (∑ j : CoTreeLink n × Fin 3,Real.exp (-a*dist (tangentPosition n i) (tangentPosition n j)))≤
      3*exponentialVolumeBound 4 a := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [tangentPosition,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_exp_coTree_dist_le n ha i.1) (by norm_num)

/-- The positive spatial rate is fixed before volume and coupling. -/
def inverseWeightRate : ℝ := LocalInverse.rate/2

def inverseRowConstant : ℝ := 49152*Real.exp 1*exponentialVolumeBound 4 inverseWeightRate

theorem inverseWeightRate_pos : 0< inverseWeightRate := by
  unfold inverseWeightRate
  exact div_pos LocalInverse.rate_pos (by norm_num)

theorem inverseRowConstant_pos : 0< inverseRowConstant := by
  have he : Real.exp (-(inverseWeightRate/4))<1 := Real.exp_lt_one_iff.mpr (by have := inverseWeightRate_pos;linarith)
  unfold inverseRowConstant exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have he' := sub_pos.mpr he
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


/-- Exact normalized exponential tilt of Euclidean volume on the same open chart. -/
theorem smallFieldLaw_eq_tilted (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    smallFieldLaw n β r=(volume.restrict (Metric.ball (0 : LogField n) r)).tilted
      (fun A => -hamiltonian n β 1 A) := by
  rw [smallFieldLaw_eq_hamiltonian n β hr hrπ]
  rfl

/-- A fixed chart radius for fluctuation estimates, independent of volume and coupling. -/
def fluctuationRadius : ℝ := actionRadius/4

theorem fluctuationRadius_pos : 0<fluctuationRadius := div_pos actionRadius_pos (by norm_num)

theorem fluctuationRadius_le_one : fluctuationRadius≤1/4 :=
  div_le_div_of_nonneg_right actionRadius_le_one (by norm_num)

/-- Dimension-independent variance control under the actual ball-conditioned Wilson law,
including the full Haar Jacobian. The majorant uses Euclidean coordinate derivatives. -/
theorem smallFieldLaw_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (F G : LogField n → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀ A,‖A‖≤2*r→
      (∑i : CoTreeLink n × Fin 3,
        (fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤G A) :
    _root_.ProbabilityTheory.variance F (smallFieldLaw n β r)≤
      (16384/β)*(∫ A,G A ∂smallFieldLaw n β r) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrπ : r≤Real.pi := by linarith [Real.two_le_pi]
  rw [smallFieldLaw_eq_tilted n β hr hrπ]
  have h := euclideanBlock_variance_le hr hr1 (hamiltonian n β 1) F G
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    hF hG (show 0<β/16384 by positivity)
    (by
      intro A hA w
      have hh := hamiltonian_hessian_coercive n hβ
        (hA.trans (show 2*r≤actionRadius by unfold fluctuationRadius at hrr;linarith [actionRadius_pos])) w
      simpa only [iteratedFDeriv_two_apply] using hh)
    hgrad
  convert! h using 1
  ring

theorem smallFieldLaw_variance_linear_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (L : LogField n →L[ℝ] ℝ) :
    _root_.ProbabilityTheory.variance L (smallFieldLaw n β r)≤(16384/β)*‖L‖^2 := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have := smallFieldLaw_probability n β hr hrπ
  have hh := smallFieldLaw_variance_le n hβ hr hrr L (fun _ => ‖L‖^2)
    L.contDiff contDiff_const (by
      intro A _
      rw [ContinuousLinearMap.fderiv]
      exact sum_blockBasis_sq_le_opNorm_sq L)
  simpa using hh

theorem smallFieldLaw_coordinate_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (l : CoTreeLink n) (j : Fin 3) :
    _root_.ProbabilityTheory.variance (fun A : LogField n => A l j) (smallFieldLaw n β r)≤16384/β := by
  have hb : 0<β := couplingThreshold_pos.trans_le hβ
  have h := smallFieldLaw_variance_linear_le n hβ hr hrr (blockCoordinate l j (ι := CoTreeLink n))
  have hn := norm_blockCoordinate_le l j
  have hs : ‖blockCoordinate l j (ι := CoTreeLink n)‖^2≤1 := by nlinarith [norm_nonneg (blockCoordinate l j (ι := CoTreeLink n))]
  exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (by positivity : 0≤16384/β))


/-- The normalized Wilson density on the unfrozen links, at the specified exterior field. -/
def frozenSmallFieldLaw (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n) :
    Measure (s → Vector) :=
  (volume.restrict (Metric.ball 0 r)).tilted
    (fun A => -hamiltonian n β 1 (freezeCoordinates s b A))

open WilsonPinnedIntegral WilsonBlockElimination Mettapedia.ProbabilityTheory.ConditionalMoments

lemma log_productJacobian_freeze {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (b : ι → Vector) (hb : ∀l∉s,‖b l‖<Real.pi)
    (A : s → Vector) (hA : ∀l,‖A l‖<Real.pi) :
    Real.log (productJacobian (freezeCoordinates s b A))=
      Real.log (productJacobian A)+∑l : {l : ι // l∉s},Real.log (haarJacobian (b l)) := by
  have hfull : freezeCoordinates s b A∈logDomain (ι) := by
    intro l hl
    simp only [Metric.mem_ball,dist_zero_right,freezeCoordinates_apply]
    split_ifs with h
    · exact hA ⟨l,h⟩
    · exact hb l h
  rw [log_productJacobian hfull,log_productJacobian (fun l _ => by simpa using hA l),
    ←Fintype.sum_subtype_add_sum_subtype (fun l : ι => l∈s)]
  congr 1
  · apply Finset.sum_congr
    · ext l;simp
    · intro l hl
      simp only [freezeCoordinates_apply,l.property,↓reduceDIte]
  · apply Finset.sum_congr
    · ext l;simp
    · intro l hl
      simp only [freezeCoordinates_apply,l.property,↓reduceDIte]

/-- Wilson weight on the actual selected group coordinates with the exterior fixed. -/
def frozenGroupWeight (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) (b : Field n) : C(s → SU2,ℝ) :=
  (reducedWeight n β 1).comp ⟨Function.updateFinset b s,continuous_updateFinset b s⟩
lemma frozenGroupWeight_pos (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) (b : Field n) (u : s → SU2) :
    0<frozenGroupWeight n β s b u := reducedWeight_pos n β 1 _

lemma expField_freeze (n : ℕ) (s : Finset (CoTreeLink n)) (b : LogField n) (A : s → Vector) :
    expField n (freezeCoordinates s b A)=Function.updateFinset (expField n b) s (fun l => expChart (A l)) := by
  funext l
  by_cases hl : l∈s <;> simp only [expField,freezeCoordinates_apply,Function.updateFinset,hl,↓reduceDIte]

/-- The logarithmic frozen law exponentiates to the exact conditional Haar
kernel. Distant exterior coordinates need only lie in the open logarithmic chart. -/
theorem measurePreserving_frozenSmallFieldLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) :
    MeasurePreserving (fun A : s → Vector => fun l => expChart (A l))
      (frozenSmallFieldLaw n β r s b)
      (normalizedLaw (Measure.pi (fun _ : s => smallHaar r)) (frozenGroupWeight n β s (expField n b))) := by
  have := smallHaar_probability hr hrπ
  have hm := measurePreserving_pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : s => smallHaar r) (fun _ => measurePreserving_smallHaar hrπ)
  let W := frozenGroupWeight n β s (expField n b)
  have hw := frozenGroupWeight_pos n β s (expField n b)
  have h := measurePreserving_tilted_measurable hm (fun u => Real.log (W u)) W.continuous.measurable.log
  rw [pi_cond_logHaar_ball_eq hr hrπ] at h
  have hj : Continuous (productJacobian (ι := s)) := by unfold productJacobian;fun_prop
  have hp : ∀ᵐA ∂volume.restrict (Metric.ball (0:s→Vector) r),0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro l hl
    have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
  have hi : Integrable (fun A : s → Vector => Real.exp (Real.log (productJacobian A)))
      (volume.restrict (Metric.ball 0 r)) :=
    ((hj.continuousOn.integrableOn_compact (isCompact_closedBall (0:s→Vector) r)).mono_set
      Metric.ball_subset_closedBall).congr (hp.mono (fun A hA => (Real.exp_log hA).symm))
  rw [tilted_tilted hi] at h
  have he : (volume.restrict (Metric.ball (0:s→Vector) r)).tilted
      ((fun A => Real.log (productJacobian A))+(fun u => Real.log (W u)) ∘ (fun A l => expChart (A l)))=
      frozenSmallFieldLaw n β r s b := by
    rw [frozenSmallFieldLaw,←tilted_add_const _ (fun A => -hamiltonian n β 1 (freezeCoordinates s b A))
      (-(∑l : {l : CoTreeLink n // l∉s},Real.log (haarJacobian (b l))))]
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : ∀l : s,‖A l‖<Real.pi := by
      intro l
      have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
    have hW : W (fun l => expChart (A l))=Real.exp (-β*action n 1 (freezeCoordinates s b A)) := by
      change reducedWeight n β 1 (Function.updateFinset (expField n b) s (fun l => expChart (A l)))=_
      rw [←expField_freeze]
      exact reducedWeight_eq_exp_action n β 1 _
    simp only [Pi.add_apply,Function.comp_apply,hW,Real.log_exp,hamiltonian,
      log_productJacobian_freeze s b hb A ha]
    ring
  rw [he] at h
  rw [normalizedLaw_eq_tilted_log _ _ hw]
  exact h

/-- The existing weighted integration map is exactly the logarithmic frozen
Wilson kernel, including its Haar factor and normalization. -/
theorem weightedProject_smallHaar_eq_frozen (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (F : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ
    weightedProject (smallHaar r) (reducedWeight n β 1) (reducedWeight_pos n β 1) sᶜ F (expField n b)=
      ∫A,F (expField n (freezeCoordinates s b A)) ∂frozenSmallFieldLaw n β r s b := by
  have := smallHaar_probability hr hrπ
  dsimp only
  rw [weightedProject_eq_integral_updateFinset]
  have hmp := measurePreserving_frozenSmallFieldLaw n β hr hrπ s b hb
  rw [normalizedLaw_eq_tilted_log _ _ (frozenGroupWeight_pos n β s (expField n b))] at hmp
  have hi := integral_map (μ := frozenSmallFieldLaw n β r s b) hmp.measurable.aemeasurable
    ((F.continuous.comp (continuous_updateFinset (expField n b) s)).aestronglyMeasurable)
  rw [hmp.map_eq] at hi
  convert hi using 1
  · rfl
  · congr 1
    funext A
    rw [expField_freeze]
    rfl

lemma frozenSmallFieldLaw_probability_of_chart (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) : IsProbabilityMeasure (frozenSmallFieldLaw n β r s b) := by
  have := smallHaar_probability hr hrπ
  have h := measurePreserving_frozenSmallFieldLaw n β hr hrπ s b hb
  apply (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mp
  rw [h.map_eq]
  exact isProbabilityMeasure_normalizedLaw _ _ (frozenGroupWeight_pos n β s (expField n b))

/-- Exact negative logarithm of the local Wilson--Haar normalizer. -/
def frozenLogPartition (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) : ℝ :=
  -Real.log (∫A in Metric.ball (0 : s → Vector) r,Real.exp (-hamiltonian n β 1 (freezeCoordinates s b A)))

@[fun_prop] lemma measurable_frozenLogPartition (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) :
    Measurable (frozenLogPartition n β r s) := by
  have hf : Measurable (fun p : LogField n × (s → Vector) => freezeCoordinates s p.1 p.2) := by
    apply measurable_pi_lambda
    intro l
    by_cases hl : l∈s
    · simpa only [freezeCoordinates_apply,dite_eq_left hl,Function.comp_def] using
        (measurable_pi_apply (⟨l,hl⟩ : s)).comp measurable_snd
    · simpa only [freezeCoordinates_apply,dite_eq_right hl,Function.comp_def] using
        (measurable_pi_apply l).comp measurable_fst
  have hm : Measurable (fun p : LogField n × (s → Vector) =>
      Real.exp (-hamiltonian n β 1 (freezeCoordinates s p.1 p.2))) := by
    simpa only [Function.comp_def,Pi.neg_apply] using ((measurable_hamiltonian n β 1).comp hf).neg.exp
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Metric.ball (0 : s → Vector) r))).measurable.log.neg


/-- Local C² regularity of the actual Wilson--Haar normalizer. -/
theorem contDiffAt_frozenLogPartition (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n))
    (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r) :
    ContDiffAt ℝ 2 (frozenLogPartition n β r s) b := by
  have hR : max r (2*r)<Real.pi := by
    rw [max_eq_right (by linarith)]
    have h := hrr.trans fluctuationRadius_le_one
    linarith [Real.two_le_pi]
  exact contDiffAt_frozen_log_partition_of_local hr hR (hamiltonian n β 1)
    (fun A hA => (contDiffAt_hamiltonian_identity n β
      (fun l => (norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)) s b hb

lemma frozenPartition_pos (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖<Real.pi) :
    0<∫A in Metric.ball (0 : s → Vector) r,Real.exp (-hamiltonian n β 1 (freezeCoordinates s b A)) := by
  have := frozenSmallFieldLaw_probability_of_chart n β hr hrπ s b hb
  dsimp only [frozenSmallFieldLaw] at this
  exact integral_exp_pos_of_tilted_probability _ _

/-- The normalizer of the energy increment relative to zero interior field.
This retains the Haar Jacobian and removes exterior-only action terms. -/
def frozenRelativeLogPartition (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n) : ℝ :=
  -Real.log (∫A in Metric.ball (0 : s → Vector) r,
    Real.exp (-(hamiltonian n β 1 (freezeCoordinates s b A)-hamiltonian n β 1 (freezeCoordinates s b 0))))

theorem frozenRelativeLogPartition_eq_sub (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖<Real.pi) :
    frozenRelativeLogPartition n β r s b=
      frozenLogPartition n β r s b-hamiltonian n β 1 (freezeCoordinates s b 0) := by
  unfold frozenRelativeLogPartition frozenLogPartition
  have he (A : s → Vector) :
      Real.exp (-(hamiltonian n β 1 (freezeCoordinates s b A)-hamiltonian n β 1 (freezeCoordinates s b 0)))=
      Real.exp (hamiltonian n β 1 (freezeCoordinates s b 0))*Real.exp (-hamiltonian n β 1 (freezeCoordinates s b A)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,Real.log_mul (Real.exp_pos _).ne' (frozenPartition_pos n β hr hrπ s b hb).ne',Real.log_exp]
  ring

theorem frozenSmallFieldLaw_probability_of_exterior_le (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖≤2*r) : IsProbabilityMeasure (frozenSmallFieldLaw n β r s b) := by
  have hr1 : 2*r≤1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrπ : r≤Real.pi := by linarith [Real.two_le_pi]
  exact frozenSmallFieldLaw_probability_of_chart n β hr hrπ s b
    (fun l hl => ((hb l hl).trans hr1).trans_lt (by linarith [Real.two_le_pi]))

theorem frozenSmallFieldLaw_probability (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖≤r) : IsProbabilityMeasure (frozenSmallFieldLaw n β r s b) :=
  frozenSmallFieldLaw_probability_of_exterior_le n β hr hrr s b
    (fun l hl => (hb l hl).trans (by linarith))

/-- Directional Hamiltonian scores have a volume-independent conditional
variance bound under the actual Wilson density, including its Haar factor.
The doubled exterior chart is available for differentiating conditional means. -/
theorem frozenSmallFieldLaw_score_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (w : LogField n) :
    _root_.ProbabilityTheory.variance
        (fun A => fderiv ℝ (hamiltonian n β 1) (freezeCoordinates s b A) w)
        (frozenSmallFieldLaw n β r s b)≤(512*β)*(∑l : CoTreeLink n,‖w l‖^2) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrA : 2*r≤actionRadius := by unfold fluctuationRadius at hrr;linarith [actionRadius_pos]
  exact euclideanBlock_fiber_score_variance_le hr hr1 (hamiltonian n β 1)
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    (show 0<β/16384 by positivity)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_coercive n hβ (hA.trans hrA) v)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_upper n hβ (hA.trans hrA) v)
    s b hb w

/-- Fluctuations of an actual conditional mean are controlled by the averaged
conditional variance, with the fixed Hessian ratio and no volume factor. -/
theorem smallFieldLaw_variance_frozenMean_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (f : (s → Vector) → ℝ) (hf : ContDiff ℝ 2 f) :
    _root_.ProbabilityTheory.variance (fun b => ∫A,f A ∂frozenSmallFieldLaw n β r s b)
        (smallFieldLaw n β r)≤
      8388608*(∫b,_root_.ProbabilityTheory.variance f (frozenSmallFieldLaw n β r s b)
        ∂smallFieldLaw n β r) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrπ : r≤Real.pi := by linarith [Real.two_le_pi]
  have hrA : 2*r≤actionRadius := by unfold fluctuationRadius at hrr;linarith [actionRadius_pos]
  have h := euclideanBlock_variance_fiberMean_le_of_local hr hr1 (hamiltonian n β 1)
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    (show 0<β/16384 by positivity) (show 0≤512*β by positivity)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_coercive n hβ (hA.trans hrA) v)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_upper n hβ (hA.trans hrA) v)
    s f hf
  have he : (512*β)/(β/16384)=8388608 := by field_simp [hβ0.ne'];ring
  rw [he,←smallFieldLaw_eq_tilted n β hr hrπ] at h
  exact h

/-- A volume-independent constant for one binary variance split. -/
def twoBlockConstant : ℝ := 16777219

lemma twoBlockConstant_pos : 0<twoBlockConstant := by norm_num [twoBlockConstant]

/-- Actual Wilson two-block approximate tensorization, including the Haar
potential and both generated conditional laws. -/
theorem smallFieldLaw_two_block_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (F : LogField n → ℝ) (hF : ContDiff ℝ 2 F) (s : Finset (CoTreeLink n)) :
    _root_.ProbabilityTheory.variance F (smallFieldLaw n β r)≤twoBlockConstant*
      ((∫b,_root_.ProbabilityTheory.variance (fun A => F (freezeCoordinates s b A))
        (frozenSmallFieldLaw n β r s b) ∂smallFieldLaw n β r)+
       (∫b,_root_.ProbabilityTheory.variance (fun A => F (freezeCoordinates sᶜ b A))
        (frozenSmallFieldLaw n β r sᶜ b) ∂smallFieldLaw n β r)) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrπ : r≤Real.pi := by linarith [Real.two_le_pi]
  have hrA : 2*r≤actionRadius := by unfold fluctuationRadius at hrr;linarith [actionRadius_pos]
  have h := euclideanBlock_two_block_variance_le_of_local hr hr1 (hamiltonian n β 1) F
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    hF (show 0<β/16384 by positivity) (show 0≤512*β by positivity)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_coercive n hβ (hA.trans hrA) v)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_upper n hβ (hA.trans hrA) v)
    s
  have he : 3+2*(512*β)/(β/16384)=twoBlockConstant := by
    unfold twoBlockConstant
    field_simp [hβ0.ne']
    ring
  dsimp only at h
  rw [he,←smallFieldLaw_eq_tilted n β hr hrπ] at h
  exact h

/-- The same split constant survives arbitrary freezing inside the doubled
co-tree chart. The exterior and every nested conditional density are explicit. -/
theorem frozenSmallFieldLaw_two_block_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (F : (s → Vector) → ℝ) (hF : ContDiff ℝ 2 F) (t : Finset s) :
    let J := fun A => hamiltonian n β 1 (freezeCoordinates s b A)
    _root_.ProbabilityTheory.variance F (frozenSmallFieldLaw n β r s b)≤twoBlockConstant*
      ((∫y,_root_.ProbabilityTheory.variance (fun A => F (freezeCoordinates t y A))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun A => -J (freezeCoordinates t y A)))
        ∂frozenSmallFieldLaw n β r s b)+
       (∫y,_root_.ProbabilityTheory.variance (fun A => F (freezeCoordinates tᶜ y A))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun A => -J (freezeCoordinates tᶜ y A)))
        ∂frozenSmallFieldLaw n β r s b)) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrA : 2*r≤actionRadius := by unfold fluctuationRadius at hrr;linarith [actionRadius_pos]
  have h := euclideanBlock_fiber_two_block_variance_le hr hr1 (hamiltonian n β 1)
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    (show 0<β/16384 by positivity) (show 0≤512*β by positivity)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_coercive n hβ (hA.trans hrA) v)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_upper n hβ (hA.trans hrA) v)
    s b hb F hF t
  have he : 3+2*(512*β)/(β/16384)=twoBlockConstant := by
    unfold twoBlockConstant
    field_simp [hβ0.ne']
    ring
  dsimp only at h
  rw [he] at h
  exact h

/-- The independent co-tree links of a given direction and parity. -/
def colourClass (n : ℕ) (c : Fin 4 × ZMod 2) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun l => linkColour l.val.val=c)

/-- Three balanced binary splits suffice for the eight link colours. -/
def tensorizationConstant : ℝ := twoBlockConstant^3

lemma tensorizationConstant_pos : 0<tensorizationConstant := pow_pos twoBlockConstant_pos _

/-- Approximate tensorization for the actual nonlinear Wilson chart law.
The constant is fixed before volume, coupling, radius and observable. -/
theorem smallFieldLaw_variance_le_sum_colours (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (F : LogField n → ℝ) (hF : ContDiff ℝ 2 F) :
    _root_.ProbabilityTheory.variance F (smallFieldLaw n β r)≤tensorizationConstant*
      (∑c : Fin 4 × ZMod 2,∫b,_root_.ProbabilityTheory.variance
        (fun A => F (freezeCoordinates (colourClass n c) b A))
        (frozenSmallFieldLaw n β r (colourClass n c) b) ∂smallFieldLaw n β r) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrπ : r≤Real.pi := by linarith [Real.two_le_pi]
  have hrA : 2*r≤actionRadius := by unfold fluctuationRadius at hrr;linarith [actionRadius_pos]
  let e : (Fin 4 × ZMod 2) ≃ (Fin 3 → Bool) := Fintype.equivOfCardEq (by norm_num)
  have h := euclideanBlock_variance_bitPartition_le_of_local hr hr1 (hamiltonian n β 1) F
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    hF (show 0<β/16384 by positivity) (show 0≤512*β by positivity)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_coercive n hβ (hA.trans hrA) v)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_upper n hβ (hA.trans hrA) v)
    3 (fun l => e (linkColour l.val.val))
  have he : 3+2*(512*β)/(β/16384)=twoBlockConstant := by
    unfold twoBlockConstant
    field_simp [hβ0.ne']
    ring
  rw [he,←smallFieldLaw_eq_tilted n β hr hrπ,←e.sum_comp] at h
  have hs (c : Fin 4 × ZMod 2) : Finset.univ.filter (fun l : CoTreeLink n =>
      e (linkColour l.val.val)=e c)=colourClass n c := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,colourClass,e.injective.eq_iff]
  simp_rw [hs] at h
  unfold coordinateVarianceBudget coordinateVariance at h
  rw [←smallFieldLaw_eq_tilted n β hr hrπ] at h
  exact h

section ColourHeatBath
open _root_.ProbabilityTheory Mettapedia.ProbabilityTheory.ConditionalMoments

/-- The sigma-algebra retaining exactly the coordinates outside a colour. -/
abbrev colourOutside (n : ℕ) (c : Fin 4 × ZMod 2) : MeasurableSpace (LogField n) :=
  MeasurableSpace.comap (fun b (l : {l // l∉colourClass n c}) => b l) inferInstance

lemma colourOutside_le (n : ℕ) (c : Fin 4 × ZMod 2) :
    colourOutside n c≤(inferInstance : MeasurableSpace (LogField n)) :=
  (show Measurable (fun (b : LogField n) (l : {l // l∉colourClass n c}) => b l) by fun_prop).comap_le

/-- Eight-colour approximate tensorization for every square-integrable mark,
under the actual nonlinear Wilson law on the product ball. -/
theorem smallFieldLaw_approximate_tensorization (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (F : LogField n → ℝ) (hF : MemLp F 2 (smallFieldLaw n β r)) :
    variance F (smallFieldLaw n β r)≤tensorizationConstant*
      (∑c : Fin 4 × ZMod 2,variance
        (F-MeasureTheory.condExp (colourOutside n c) (smallFieldLaw n β r) F) (smallFieldLaw n β r)) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrπ : r≤Real.pi := by linarith [Real.two_le_pi]
  have hrA : 2*r≤actionRadius := by unfold fluctuationRadius at hrr;linarith [actionRadius_pos]
  have h := euclideanBlock_variance_colours_le hr hr1 (hamiltonian n β 1)
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    (show 0<β/16384 by positivity) (show 0≤512*β by positivity)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_coercive n hβ (hA.trans hrA) v)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_upper n hβ (hA.trans hrA) v)
    3 (κ := Fin 4 × ZMod 2) (by norm_num) (fun l => linkColour l.val.val) F
    (by simpa only [←smallFieldLaw_eq_tilted n β hr hrπ] using hF)
  have he : 3+2*(512*β)/(β/16384)=twoBlockConstant := by
    unfold twoBlockConstant
    field_simp [hβ0.ne']
    ring
  dsimp only at h
  rw [he,←smallFieldLaw_eq_tilted n β hr hrπ] at h
  unfold tensorizationConstant colourOutside colourClass
  convert! h using 1

/-- One random-scan update of the eight actual conditional expectations. -/
def heatBath (n : ℕ) (β r : ℝ) (F : LogField n → ℝ) : LogField n → ℝ :=
  averageCondExp (μ := smallFieldLaw n β r) (colourOutside n) F

lemma heatBath_memLp (n : ℕ) (β r : ℝ) (F : LogField n → ℝ)
    (hF : MemLp F 2 (smallFieldLaw n β r)) :
    MemLp (heatBath n β r F) 2 (smallFieldLaw n β r) :=
  averageCondExp_memLp _ _ hF

lemma integral_heatBath (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (F : LogField n → ℝ) :
    (∫A,heatBath n β r F A ∂smallFieldLaw n β r)=∫A,F A ∂smallFieldLaw n β r := by
  have := smallFieldLaw_probability n β hr hrπ
  exact integral_averageCondExp _ (colourOutside_le n) F

/-- The contraction factor is fixed before volume, coupling and chart radius. -/
theorem variance_heatBath_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (F : LogField n → ℝ) (hF : MemLp F 2 (smallFieldLaw n β r)) :
    variance (heatBath n β r F) (smallFieldLaw n β r)≤
      Real.exp (-1/(8*tensorizationConstant))*variance F (smallFieldLaw n β r) := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have := smallFieldLaw_probability n β hr hrπ
  have h := variance_averageCondExp_le_exp (colourOutside n) (colourOutside_le n)
    F hF tensorizationConstant_pos (smallFieldLaw_approximate_tensorization n hβ hr hrr F hF)
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

lemma integral_heatBath_mul_comm (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (F G : LogField n → ℝ) (hF : MemLp F 2 (smallFieldLaw n β r))
    (hG : MemLp G 2 (smallFieldLaw n β r)) :
    (∫A,heatBath n β r F A*G A ∂smallFieldLaw n β r)=
      ∫A,F A*heatBath n β r G A ∂smallFieldLaw n β r := by
  have := smallFieldLaw_probability n β hr hrπ
  exact integral_averageCondExp_mul_comm _ (colourOutside_le n) F G hF hG

lemma integral_heatBath_mul_self_nonneg (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (F : LogField n → ℝ) (hF : MemLp F 2 (smallFieldLaw n β r)) :
    0≤∫A,heatBath n β r F A*F A ∂smallFieldLaw n β r := by
  have := smallFieldLaw_probability n β hr hrπ
  exact integral_averageCondExp_mul_self_nonneg _ (colourOutside_le n) F hF

/-- Outside-colour information within an already frozen chart. -/
abbrev frozenColourOutside (n : ℕ) (s : Finset (CoTreeLink n)) (c : Fin 4 × ZMod 2) :
    MeasurableSpace (s → Vector) :=
  MeasurableSpace.comap (fun y (i : {i : s // linkColour i.val.val.val≠c}) => y i) inferInstance

/-- Eight-colour approximate tensorization, with the same constant, under
any admissible frozen co-tree exterior. No zero-mean assertion is made. -/
theorem frozenSmallFieldLaw_approximate_tensorization (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenSmallFieldLaw n β r s b)) :
    variance F (frozenSmallFieldLaw n β r s b)≤tensorizationConstant*
      (∑c : Fin 4 × ZMod 2,variance
        (F-MeasureTheory.condExp (frozenColourOutside n s c) (frozenSmallFieldLaw n β r s b) F)
        (frozenSmallFieldLaw n β r s b)) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have hrA : 2*r≤actionRadius := by unfold fluctuationRadius at hrr;linarith [actionRadius_pos]
  have h := euclideanBlock_fiber_variance_colours_le hr hr1 (hamiltonian n β 1)
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    (show 0<β/16384 by positivity) (show 0≤512*β by positivity)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_coercive n hβ (hA.trans hrA) v)
    (by
      intro A hA v
      simpa only [iteratedFDeriv_two_apply] using hamiltonian_hessian_upper n hβ (hA.trans hrA) v)
    s b hb 3 (κ := Fin 4 × ZMod 2) (by norm_num) (fun l : s => linkColour l.val.val.val) F hF
  have he : 3+2*(512*β)/(β/16384)=twoBlockConstant := by
    unfold twoBlockConstant
    field_simp [hβ0.ne']
    ring
  dsimp only at h
  rw [he] at h
  have hm (c : Fin 4 × ZMod 2) := comap_subtype_restrict_congr (E := Vector)
    (fun l : s => l∉Finset.univ.filter (fun l : s => linkColour l.val.val.val=c))
    (fun l : s => linkColour l.val.val.val≠c) (fun _ => by simp)
  simp_rw [hm] at h
  exact h

lemma frozenColourOutside_le (n : ℕ) (s : Finset (CoTreeLink n)) (c : Fin 4 × ZMod 2) :
    frozenColourOutside n s c≤(inferInstance : MeasurableSpace (s → Vector)) :=
  (show Measurable (fun (y : s → Vector) (i : {i : s // linkColour i.val.val.val≠c}) => y i) by fun_prop).comap_le

/-- Random-scan updates on the coordinates left free by a specified exterior. -/
def frozenHeatBath (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n)
    (F : (s → Vector) → ℝ) : (s → Vector) → ℝ :=
  averageCondExp (μ := frozenSmallFieldLaw n β r s b) (frozenColourOutside n s) F

lemma frozenHeatBath_memLp (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenSmallFieldLaw n β r s b)) :
    MemLp (frozenHeatBath n β r s b F) 2 (frozenSmallFieldLaw n β r s b) :=
  averageCondExp_memLp _ _ hF

/-- The same volume-independent variance rate holds for every admissible
frozen exterior. Its nonzero conditional means remain part of the law. -/
theorem variance_frozenHeatBath_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenSmallFieldLaw n β r s b)) :
    variance (frozenHeatBath n β r s b F) (frozenSmallFieldLaw n β r s b)≤
      Real.exp (-1/(8*tensorizationConstant))*variance F (frozenSmallFieldLaw n β r s b) := by
  have := frozenSmallFieldLaw_probability_of_exterior_le n β hr hrr s b hb
  have h := variance_averageCondExp_le_exp (frozenColourOutside n s) (frozenColourOutside_le n s)
    F hF tensorizationConstant_pos (frozenSmallFieldLaw_approximate_tensorization n hβ hr hrr s b hb F hF)
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

lemma integral_frozenHeatBath (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r) (F : (s → Vector) → ℝ) :
    (∫A,frozenHeatBath n β r s b F A ∂frozenSmallFieldLaw n β r s b)=
      ∫A,F A ∂frozenSmallFieldLaw n β r s b := by
  have := frozenSmallFieldLaw_probability_of_exterior_le n β hr hrr s b hb
  exact integral_averageCondExp _ (frozenColourOutside_le n s) F

lemma integral_frozenHeatBath_mul_comm (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (F G : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenSmallFieldLaw n β r s b))
    (hG : MemLp G 2 (frozenSmallFieldLaw n β r s b)) :
    (∫A,frozenHeatBath n β r s b F A*G A ∂frozenSmallFieldLaw n β r s b)=
      ∫A,F A*frozenHeatBath n β r s b G A ∂frozenSmallFieldLaw n β r s b := by
  have := frozenSmallFieldLaw_probability_of_exterior_le n β hr hrr s b hb
  exact integral_averageCondExp_mul_comm _ (frozenColourOutside_le n s) F G hF hG

lemma integral_frozenHeatBath_mul_self_nonneg (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenSmallFieldLaw n β r s b)) :
    0≤∫A,frozenHeatBath n β r s b F A*F A ∂frozenSmallFieldLaw n β r s b := by
  have := frozenSmallFieldLaw_probability_of_exterior_le n β hr hrr s b hb
  exact integral_averageCondExp_mul_self_nonneg _ (frozenColourOutside_le n s) F hF


end ColourHeatBath

/-- Uniform conditional variance for the same Haar Hamiltonian, with arbitrary frozen links. -/
theorem frozenSmallFieldLaw_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r)
    (F G : (s → Vector) → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀ A,‖A‖≤2*r→
      (∑i : s × Fin 3,(fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤G A) :
    _root_.ProbabilityTheory.variance F (frozenSmallFieldLaw n β r s b)≤
      (16384/β)*(∫ A,G A ∂frozenSmallFieldLaw n β r s b) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by have h := hrr.trans fluctuationRadius_le_one;linarith
  have h := euclideanBlock_fiber_variance_le hr hr1 (hamiltonian n β 1)
    (by
      intro A hA
      exact (contDiffAt_hamiltonian_identity n β (fun l =>
        ((norm_le_pi_norm A l).trans_lt hA).trans (by linarith [Real.two_le_pi]))).of_le (by simp))
    (show 0<β/16384 by positivity)
    (by
      intro A hA w
      have hh := hamiltonian_hessian_coercive n hβ
        (hA.trans (show 2*r≤actionRadius by unfold fluctuationRadius at hrr;linarith [actionRadius_pos])) w
      simpa only [iteratedFDeriv_two_apply] using hh)
    s b hb F G hF hG (by
      intro A hA
      convert! hgrad A hA using 1)
  unfold frozenSmallFieldLaw
  convert! h using 1
  ring

theorem frozenSmallFieldLaw_variance_linear_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r)
    (L : (s → Vector) →L[ℝ] ℝ) :
    _root_.ProbabilityTheory.variance L (frozenSmallFieldLaw n β r s b)≤(16384/β)*‖L‖^2 := by
  have := frozenSmallFieldLaw_probability n β hr hrr s b hb
  have hh := frozenSmallFieldLaw_variance_le n hβ hr hrr s b hb L (fun _ => ‖L‖^2)
    L.contDiff contDiff_const (by
      intro A _
      rw [ContinuousLinearMap.fderiv]
      exact sum_blockBasis_sq_le_opNorm_sq L)
  simpa using hh

/-- Conditional coordinates are centered at their actual conditional means. -/
theorem frozenSmallFieldLaw_coordinate_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r) (l : s) (j : Fin 3) :
    _root_.ProbabilityTheory.variance (fun A : s → Vector => A l j)
      (frozenSmallFieldLaw n β r s b)≤16384/β := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have h := frozenSmallFieldLaw_variance_linear_le n hβ hr hrr s b hb (blockCoordinate l j)
  have hn := norm_blockCoordinate_le l j
  have hs : ‖blockCoordinate l j‖^2≤1 := by nlinarith [norm_nonneg (blockCoordinate l j)]
  exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (by positivity : 0≤16384/β))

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
  refine congrArg SU2WilsonBlockIntegration.potential (congrArg StrongCouplingCrossing.holonomy ?_)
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

/-! ## Quantitative relative centering -/

/-- The inverse coordinate identification between the sup chart and the Euclidean tangent. -/
def fieldTangent (n : ℕ) : LogField n →L[ℝ] Tangent n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => WithLp.toLp 2 (fun i => A i.1 i.2)
    map_add' := by intro x y;ext i;rfl
    map_smul' := by intro r x;ext i;rfl }

@[simp] theorem tangentField_fieldTangent (n : ℕ) (A : LogField n) :
    tangentField n (fieldTangent n A)=A := by ext l i;rfl

@[simp] theorem fieldTangent_tangentField (n : ℕ) (x : Tangent n) :
    fieldTangent n (tangentField n x)=x := by ext i;rfl

lemma norm_fieldTangent_single (n : ℕ) (j : CoTreeLink n) (v : Vector) :
    ‖fieldTangent n (Pi.single j v)‖=‖v‖ := by
  have h := tangentField_norm_square n (fieldTangent n (Pi.single j v))
  rw [tangentField_fieldTangent] at h
  have hs : (∑l : CoTreeLink n,‖(Pi.single j v : LogField n) l‖^2)=‖v‖^2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  rw [hs] at h
  nlinarith [norm_nonneg (fieldTangent n (Pi.single j v)),norm_nonneg v]

theorem hamiltonian_hessian_mixed_bound (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {A : LogField n} (hA : ‖A‖≤actionRadius) (j k : CoTreeLink n) (v w : Vector) :
    |iteratedFDeriv ℝ 2 (hamiltonian n β 1) A ![Pi.single j v,Pi.single k w]|≤
      512*β*‖v‖*‖w‖ := by
  have he := hessianOperator_inner n β A (fieldTangent n (Pi.single j v)) (fieldTangent n (Pi.single k w))
  rw [tangentField_fieldTangent,tangentField_fieldTangent] at he
  rw [←he]
  have h := (abs_real_inner_le_norm (hessianOperator n β A (fieldTangent n (Pi.single j v)))
      (fieldTangent n (Pi.single k w))).trans
    (mul_le_mul_of_nonneg_right ((hessianOperator n β A).le_opNorm (fieldTangent n (Pi.single j v)))
      (norm_nonneg (fieldTangent n (Pi.single k w))))
  rw [norm_fieldTangent_single,norm_fieldTangent_single] at h
  exact h.trans (by gcongr;exact norm_hessianOperator_le n hβ hA)

/-- Linkwise Riesz representation of the differential, with the chart sup norm. -/
def gradientMap (n : ℕ) : (LogField n →L[ℝ] ℝ) →L[ℝ] LogField n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L j => (InnerProductSpace.toDual ℝ Vector).symm
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : CoTreeLink n => Vector) j))
    map_add' := by intro x y;ext j;simp only [ContinuousLinearMap.add_comp,map_add,Pi.add_apply]
    map_smul' := by intro r x;ext j;simp only [ContinuousLinearMap.smul_comp,map_smul,RingHom.id_apply,Pi.smul_apply] }

theorem gradientMap_inner (n : ℕ) (L : LogField n →L[ℝ] ℝ) (j : CoTreeLink n) (v : Vector) :
    inner ℝ (gradientMap n L j) v=L (Pi.single j v) := by
  change inner ℝ ((InnerProductSpace.toDual ℝ Vector).symm _) v=_
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem norm_gradientMap_le (n : ℕ) (L : LogField n →L[ℝ] ℝ) {C : ℝ} (hC : 0≤C)
    (hL : ∀ j v,|L (Pi.single j v)|≤C*‖v‖) : ‖gradientMap n L‖≤C := by
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro j
  change ‖(InnerProductSpace.toDual ℝ Vector).symm
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : CoTreeLink n => Vector) j))‖≤C
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  exact hL j v

def logGradient (n : ℕ) (β : ℝ) (c : CoarseConfig n) (A : LogField n) : LogField n :=
  gradientMap n (fderiv ℝ (hamiltonian n β c) A)

theorem logGradient_identity_zero (n : ℕ) {β : ℝ} (hβ : 0≤β) : logGradient n β 1 0=0 := by
  rw [logGradient,hamiltonian_fderiv_zero n hβ,map_zero]

theorem hasFDerivAt_logGradient (n : ℕ) (β : ℝ) (c : CoarseConfig n) (A : LogField n)
    (hc : ContDiffAt ℝ ω (hamiltonian n β c) A) :
    HasFDerivAt (logGradient n β c)
      ((gradientMap n).comp (fderiv ℝ (fderiv ℝ (hamiltonian n β c)) A)) A := by
  exact (gradientMap n).hasFDerivAt.comp A
    ((hc.fderiv_right (by simp : (1:ℕ∞ω)+1≤ω)).differentiableAt one_ne_zero).hasFDerivAt

/-- The exact identity Hessian inverse, transported to logarithmic coordinates. -/
def preconditioner (n : ℕ) (β : ℝ) : LogField n →L[ℝ] LogField n :=
  (tangentField n).comp ((inverseHessian n β 0).comp (fieldTangent n))

theorem inverseHessian_row (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (i : CoTreeLink n × Fin 3) :
    ∑ j : CoTreeLink n × Fin 3,|inverseHessian n β 0 (EuclideanSpace.basisFun _ ℝ j) i| ≤ inverseRowConstant/β := by
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans
    (inverseHessian_weighted_row n hβ (A := (0:LogField n)) (by simpa only [norm_zero] using actionRadius_pos.le) i)
  have h : 1≤Real.exp (inverseWeightRate*dist (tangentPosition n i) (tangentPosition n j)) :=
    Real.one_le_exp (mul_nonneg inverseWeightRate_pos.le dist_nonneg)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem norm_preconditioner_apply (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β) (A : LogField n) :
    ‖preconditioner n β A‖≤(3*inverseRowConstant/β)*‖A‖ := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hC := inverseRowConstant_pos
  have hcoord (i : CoTreeLink n × Fin 3) :
      |inverseHessian n β 0 (fieldTangent n A) i|≤(inverseRowConstant/β)*‖A‖ := by
    rw [LocalInverse.apply_eq_sum]
    calc
      _ ≤ ∑ j : CoTreeLink n × Fin 3,|fieldTangent n A j*inverseHessian n β 0 (EuclideanSpace.basisFun _ ℝ j) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : CoTreeLink n × Fin 3,‖A‖*|inverseHessian n β 0 (EuclideanSpace.basisFun _ ℝ j) i| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (PiLp.norm_apply_le (A j.1) j.2).trans (norm_le_pi_norm A j.1)
      _ = ‖A‖*∑ j : CoTreeLink n × Fin 3,|inverseHessian n β 0 (EuclideanSpace.basisFun _ ℝ j) i| := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖A‖*(inverseRowConstant/β) := mul_le_mul_of_nonneg_left (inverseHessian_row n hβ i) (norm_nonneg _)
      _ = _ := mul_comm _ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  calc
    ‖preconditioner n β A j‖ ≤ ∑ i : Fin 3,|preconditioner n β A j i| := by
      let v : Vector := preconditioner n β A j
      have he := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
      simp only [EuclideanSpace.basisFun_repr] at he
      calc
        ‖v‖ = ‖∑ i : Fin 3,v i • EuclideanSpace.basisFun _ ℝ i‖ := congrArg norm he.symm
        _ ≤ ∑ i : Fin 3,‖v i • EuclideanSpace.basisFun _ ℝ i‖ := norm_sum_le _ _
        _ = _ := by simp [norm_smul,v]
    _ ≤ ∑ i : Fin 3,(inverseRowConstant/β)*‖A‖ := Finset.sum_le_sum (fun i _ => hcoord (j,i))
    _ = _ := by simp;ring

theorem gradientMap_hessian (n : ℕ) (β : ℝ) (A h : LogField n) :
    gradientMap n (fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) A h)=
      tangentField n (hessianOperator n β A (fieldTangent n h)) := by
  ext j i
  have hl := gradientMap_inner n (fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) A h) j
    (EuclideanSpace.basisFun _ ℝ i)
  have hr := hessianOperator_inner n β A (fieldTangent n h)
    (EuclideanSpace.basisFun _ ℝ (j,i))
  rw [tangentField_fieldTangent,tangentField_basis,iteratedFDeriv_two_apply] at hr
  simp only [EuclideanSpace.inner_basisFun_real] at hl hr
  exact hl.trans hr.symm

theorem preconditioner_hessian_zero (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β) (h : LogField n) :
    preconditioner n β (gradientMap n (fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) 0 h))=h := by
  rw [gradientMap_hessian]
  change tangentField n (inverseHessian n β 0 (fieldTangent n
    (tangentField n (hessianOperator n β 0 (fieldTangent n h)))))=h
  rw [fieldTangent_tangentField]
  have hi := congrArg (fun T : Tangent n →L[ℝ] Tangent n => T (fieldTangent n h))
    (inverse_mul_hessian n hβ (A := 0) (by simpa only [norm_zero] using actionRadius_pos.le))
  simp only [mul_apply_eq_comp,one_apply_eq_self] at hi
  rw [hi,tangentField_fieldTangent]

theorem preconditioner_injective (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β) :
    Function.Injective (preconditioner n β) := by
  have hi (h : LogField n) :
      tangentField n (hessianOperator n β 0 (fieldTangent n (preconditioner n β h)))=h := by
    change tangentField n (hessianOperator n β 0 (fieldTangent n
      (tangentField n (inverseHessian n β 0 (fieldTangent n h)))))=h
    rw [fieldTangent_tangentField]
    have he := congrArg (fun T : Tangent n →L[ℝ] Tangent n => T (fieldTangent n h))
      (hessian_mul_inverse n hβ (A := 0) (by simpa only [norm_zero] using actionRadius_pos.le))
    simp only [mul_apply_eq_comp,one_apply_eq_self] at he
    rw [he,tangentField_fieldTangent]
  intro h k he
  rw [←hi h,he,hi]

/-- A fixed preconditioned gradient step for the actual background Hamiltonian. -/
def centeringStep (n : ℕ) (β : ℝ) (B : Background n) (A : LogField n) : LogField n :=
  A-preconditioner n β (logGradient n β (backgroundConfig n B) A)

theorem centeringStep_fixed_iff (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (B : Background n) (A : LogField n) :
    centeringStep n β B A=A ↔ logGradient n β (backgroundConfig n B) A=0 := by
  rw [centeringStep,sub_eq_self]
  exact (preconditioner_injective n hβ).eq_iff' (map_zero _)

theorem hasFDerivAt_centeringStep (n : ℕ) (β : ℝ) (B : Background n) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) :
    HasFDerivAt (centeringStep n β B)
      ((1 : LogField n →L[ℝ] LogField n)-
        (preconditioner n β).comp ((gradientMap n).comp
          (fderiv ℝ (fderiv ℝ (hamiltonian n β (backgroundConfig n B))) A))) A := by
  exact (hasFDerivAt_id A).sub ((preconditioner n β).hasFDerivAt.comp A
    (hasFDerivAt_logGradient n β (backgroundConfig n B) A (contDiffAt_hamiltonian_background n β B hA)))

/-! ### Local mixed responses without a volume factor -/

theorem abs_sum_plaquette_le (n : ℕ) (j : CoTreeLink n)
    (f : Plaquette 4 (doubleIndex n) → ℝ) {M : ℝ} (hM : 0≤M)
    (hzero : ∀ p,j.val.val∉support p→f p=0) (hb : ∀ p,|f p|≤M) : |∑ p,f p|≤64*M := by
  let s := Finset.univ.filter (fun p : Plaquette 4 (doubleIndex n) => j.val.val∈support p)
  have he : (∑ p,f p)=∑ p∈s,f p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs with h
    · rfl
    · exact hzero p h
  rw [he]
  calc
    _ ≤ ∑ p∈s,|f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p∈s,M := Finset.sum_le_sum (fun p _ => hb p)
    _ = (s.card:ℝ)*M := by simp
    _ ≤ 64*M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast card_incident_le 4 (doubleIndex n) j.val.val

theorem norm_backgroundPlaquette_add_le (n : ℕ) (B : Background n) (A : LogField n)
    (p : Plaquette 4 (doubleIndex n)) :
    ‖backgroundPlaquette n B p+plaquetteField n p A‖≤‖A‖+‖B‖ := by
  have h := (norm_add_le (backgroundPlaquette n B p) (plaquetteField n p A)).trans
    (add_le_add (norm_backgroundPlaquette_le n B p) (norm_plaquetteField_apply_le n p A))
  simpa only [add_comm] using h

theorem action_background_hessian_mixed_variation (n : ℕ) (B : Background n) {A : LogField n}
    (hAB : ‖A‖+‖B‖≤1) (h : LogField n) (j : CoTreeLink n) (v : Vector) :
    |iteratedFDeriv ℝ 2 (action n (backgroundConfig n B)) A ![h,Pi.single j v]-
      iteratedFDeriv ℝ 2 (action n 1) 0 ![h,Pi.single j v]|≤
      (4096*Real.exp 4*(‖A‖+‖B‖))*‖h‖*‖v‖ := by
  rw [iteratedFDeriv_action_background,iteratedFDeriv_action_identity]
  simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero,←Finset.sum_sub_distrib]
  have hn p := norm_backgroundPlaquette_add_le n B A p
  let f (p : Plaquette 4 (doubleIndex n)) :=
    iteratedFDeriv ℝ 2 logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)
      (fun i => plaquetteField n p (![h,Pi.single j v] i))-
    iteratedFDeriv ℝ 2 logarithmicPlaquette 0 (fun i => plaquetteField n p (![h,Pi.single j v] i))
  have hz (p : Plaquette 4 (doubleIndex n)) (hp : j.val.val∉support p) : f p=0 := by
    have hv : ∀ x : PlaquetteVector,iteratedFDeriv ℝ 2 logarithmicPlaquette x
        (fun i => plaquetteField n p (![h,Pi.single j v] i))=0 := by
      intro x
      apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
      exact plaquetteField_single_zero n p j v hp
    simp only [f,hv,sub_self]
  have hb (p : Plaquette 4 (doubleIndex n)) :
      |f p|≤(64*Real.exp 4*(‖A‖+‖B‖))*‖h‖*‖v‖ := by
    have hc := (logarithmicPlaquette_hessian_variation ((hn p).trans hAB)).trans
      (mul_le_mul_of_nonneg_left (hn p) (by positivity : 0≤64*Real.exp 4))
    have hh := (iteratedFDeriv ℝ 2 logarithmicPlaquette (backgroundPlaquette n B p+plaquetteField n p A)-
      iteratedFDeriv ℝ 2 logarithmicPlaquette 0).le_of_opNorm_le hc
      (fun i : Fin 2 => plaquetteField n p (![h,Pi.single j v] i))
    simp only [sub_apply,Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    have hv : ‖plaquetteField n p (Pi.single j v)‖≤‖v‖ := by
      simpa only [Pi.norm_single] using norm_plaquetteField_apply_le n p (Pi.single j v)
    exact hh.trans (by
      calc
        _ ≤ (64*Real.exp 4*(‖A‖+‖B‖))*(‖h‖*‖v‖) := by gcongr;exact norm_plaquetteField_apply_le n p h
        _ = _ := by ring)
  have hs := abs_sum_plaquette_le n j f (by positivity) hz hb
  convert! hs using 1; ring

theorem logarithmicPlaquette_gradient_variation {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖iteratedFDeriv ℝ 1 logarithmicPlaquette A-iteratedFDeriv ℝ 1 logarithmicPlaquette 0‖≤
      16*Real.exp 4*‖A‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 1 logarithmicPlaquette) :=
    contDiff_logarithmicPlaquette.differentiable_iteratedFDeriv (by decide)
  have hb : ∀ B∈Metric.closedBall (0:PlaquetteVector) 1,
      ‖fderiv ℝ (iteratedFDeriv ℝ 1 logarithmicPlaquette) B‖≤16*Real.exp 4 := by
    intro B hB
    rw [norm_fderiv_iteratedFDeriv]
    refine (norm_iteratedFDeriv_logarithmicPlaquette (by decide : 2≠0) B).trans ?_
    have hn : ‖B‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
    norm_num only
    gcongr
    linarith
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hd x) hb
    (convex_closedBall (0:PlaquetteVector) 1)
    (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
  simpa only [sub_zero] using h

theorem action_background_gradient_at_zero (n : ℕ) (B : Background n) (hB : ‖B‖≤1)
    (j : CoTreeLink n) (v : Vector) :
    |fderiv ℝ (action n (backgroundConfig n B)) 0 (Pi.single j v)-
      fderiv ℝ (action n 1) 0 (Pi.single j v)|≤1024*Real.exp 4*‖B‖*‖v‖ := by
  have ha : ∀ c : CoarseConfig n,fderiv ℝ (action n c) 0 (Pi.single j v)=
      iteratedFDeriv ℝ 1 (action n c) 0 (fun _ => Pi.single j v) := by intro c;rw [iteratedFDeriv_one_apply]
  rw [ha,ha,iteratedFDeriv_action_background,iteratedFDeriv_action_identity]
  simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,add_zero,←Finset.sum_sub_distrib]
  let f (p : Plaquette 4 (doubleIndex n)) :=
    iteratedFDeriv ℝ 1 logarithmicPlaquette (backgroundPlaquette n B p) (fun _ => plaquetteField n p (Pi.single j v))-
    iteratedFDeriv ℝ 1 logarithmicPlaquette 0 (fun _ => plaquetteField n p (Pi.single j v))
  have hz (p : Plaquette 4 (doubleIndex n)) (hp : j.val.val∉support p) : f p=0 := by
    simp only [f,plaquetteField_single_zero n p j v hp,iteratedFDeriv_one_apply,map_zero,sub_self]
  have hb (p : Plaquette 4 (doubleIndex n)) : |f p|≤16*Real.exp 4*‖B‖*‖v‖ := by
    have hc := (logarithmicPlaquette_gradient_variation ((norm_backgroundPlaquette_le n B p).trans hB)).trans
      (mul_le_mul_of_nonneg_left (norm_backgroundPlaquette_le n B p) (by positivity : 0≤16*Real.exp 4))
    have hh := (iteratedFDeriv ℝ 1 logarithmicPlaquette (backgroundPlaquette n B p)-iteratedFDeriv ℝ 1 logarithmicPlaquette 0).le_of_opNorm_le hc
      (fun _ : Fin 1 => plaquetteField n p (Pi.single j v))
    simp only [sub_apply,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] at hh
    refine hh.trans ?_
    gcongr
    simpa only [Pi.norm_single] using norm_plaquetteField_apply_le n p (Pi.single j v)
  have hs := abs_sum_plaquette_le n j f (by positivity) hz hb
  convert! hs using 1; ring

theorem haar_hessian_mixed_sum (n : ℕ) (A h : LogField n) (j : CoTreeLink n) (v : Vector) :
    (∑ l : CoTreeLink n,iteratedFDeriv ℝ 2 haarPotential (A l) ![h l,(Pi.single j v : LogField n) l])=
      iteratedFDeriv ℝ 2 haarPotential (A j) ![h j,v] := by
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same]
  · intro k _ hkj
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    change (Pi.single j v : LogField n) k=0
    simp [hkj]
  · simp

theorem haar_hessian_mixed_bound (n : ℕ) {A : LogField n} (hA : ‖A‖≤1)
    (h : LogField n) (j : CoTreeLink n) (v : Vector) :
    |iteratedFDeriv ℝ 2 haarPotential (A j) ![h j,v]|≤64*Real.exp 2*‖h‖*‖v‖ := by
  have hb := (iteratedFDeriv ℝ 2 haarPotential (A j)).le_of_opNorm_le
    (norm_haarPotential_hessian_le ((norm_le_pi_norm A j).trans hA)) ![h j,v]
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hb
  refine hb.trans ?_
  calc
    _ ≤ (64*Real.exp 2)*(‖h‖*‖v‖) := by gcongr;exact norm_le_pi_norm h j
    _ = _ := by ring

theorem hamiltonian_background_hessian_mixed_variation (n : ℕ) (B : Background n) {β : ℝ} (hβ : 0≤β)
    {A : LogField n} (hAB : ‖A‖+‖B‖≤1) (h : LogField n) (j : CoTreeLink n) (v : Vector) :
    |iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A ![h,Pi.single j v]-
      iteratedFDeriv ℝ 2 (hamiltonian n β 1) 0 ![h,Pi.single j v]|≤
      (β*(4096*Real.exp 4*(‖A‖+‖B‖))+128*Real.exp 2)*‖h‖*‖v‖ := by
  have hA : ‖A‖≤1 := (le_add_of_nonneg_right (norm_nonneg B)).trans hAB
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans hA).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian_background n β B A 2 hd,
    iteratedFDeriv_hamiltonian_identity n β 0 2 (by intro l;simpa using Real.pi_pos)]
  simp only [add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.proj_apply]
  have hjA := haar_hessian_mixed_bound n hA h j v
  have hj0 := haar_hessian_mixed_bound n (A := 0) (by simp) h j v
  have hc := action_background_hessian_mixed_variation n B hAB h j v
  have he (X : LogField n) :
      (∑ l : CoTreeLink n,iteratedFDeriv ℝ 2 haarPotential (X l) (fun i => (![h,Pi.single j v] i) l))=
      iteratedFDeriv ℝ 2 haarPotential (X j) ![h j,v] := by
    calc
      _ = ∑ l : CoTreeLink n,iteratedFDeriv ℝ 2 haarPotential (X l) ![h l,(Pi.single j v : LogField n) l] := by
        apply Finset.sum_congr rfl
        intro l _
        apply congrArg (iteratedFDeriv ℝ 2 haarPotential (X l))
        funext i
        fin_cases i <;> rfl
      _ = _ := haar_hessian_mixed_sum n X h j v
  rw [he,he]
  have hp := mul_le_mul_of_nonneg_left hc hβ
  have hcL := (abs_le.mp hc).1
  have hcR := (abs_le.mp hc).2
  have hjAL := (abs_le.mp hjA).1
  have hjAR := (abs_le.mp hjA).2
  have hj0L := (abs_le.mp hj0).1
  have hj0R := (abs_le.mp hj0).2
  have hpL := mul_le_mul_of_nonneg_left hcL hβ
  have hpR := mul_le_mul_of_nonneg_left hcR hβ
  rw [abs_le]
  constructor <;> nlinarith only [hpL,hpR,hjAL,hjAR,hj0L,hj0R]

theorem hamiltonian_gradient_background_difference (n : ℕ) (β : ℝ) (B : Background n) (h : LogField n) :
    fderiv ℝ (hamiltonian n β (backgroundConfig n B)) 0 h-fderiv ℝ (hamiltonian n β 1) 0 h=
      β*(fderiv ℝ (action n (backgroundConfig n B)) 0 h-fderiv ℝ (action n 1) 0 h) := by
  have hc := congrArg (fun T => T (fun _ : Fin 1 => h))
    (iteratedFDeriv_hamiltonian_background n β B 0 1 (by intro l;simpa using Real.pi_pos))
  have hi := congrArg (fun T => T (fun _ : Fin 1 => h))
    (iteratedFDeriv_hamiltonian_identity n β 0 1 (by intro l;simpa using Real.pi_pos))
  simp only [iteratedFDeriv_one_apply,add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply] at hc hi
  linarith

theorem norm_logGradient_background_zero (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (B : Background n) (hB : ‖B‖≤1) :
    ‖logGradient n β (backgroundConfig n B) 0‖≤1024*β*Real.exp 4*‖B‖ := by
  have he : logGradient n β (backgroundConfig n B) 0=
      gradientMap n (fderiv ℝ (hamiltonian n β (backgroundConfig n B)) 0-fderiv ℝ (hamiltonian n β 1) 0) := by
    rw [map_sub]
    change logGradient n β (backgroundConfig n B) 0=
      logGradient n β (backgroundConfig n B) 0-logGradient n β 1 0
    rw [logGradient_identity_zero n hβ,sub_zero]
  rw [he]
  apply norm_gradientMap_le n _ (by positivity)
  intro j v
  rw [sub_apply,hamiltonian_gradient_background_difference,abs_mul,abs_of_nonneg hβ]
  have hb := mul_le_mul_of_nonneg_left (action_background_gradient_at_zero n B hB j v) hβ
  convert! hb using 1; ring

theorem norm_centeringStep_zero (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (B : Background n) (hB : ‖B‖≤1) :
    ‖centeringStep n β B 0‖≤(3072*inverseRowConstant*Real.exp 4)*‖B‖ := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hC := inverseRowConstant_pos
  rw [centeringStep,zero_sub,norm_neg]
  calc
    _ ≤ (3*inverseRowConstant/β)*‖logGradient n β (backgroundConfig n B) 0‖ := norm_preconditioner_apply n hβ _
    _ ≤ (3*inverseRowConstant/β)*(1024*β*Real.exp 4*‖B‖) := by
      gcongr
      exact norm_logGradient_background_zero n hβ0.le B hB
    _ = _ := by field_simp;ring

theorem norm_fderiv_centeringStep_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (B : Background n) {A : LogField n} (hAB : ‖A‖+‖B‖≤1) :
    ‖fderiv ℝ (centeringStep n β B) A‖≤
      (3*inverseRowConstant/β)*(β*(4096*Real.exp 4*(‖A‖+‖B‖))+128*Real.exp 2) := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hC := inverseRowConstant_pos
  have hA : ‖A‖≤1 := (le_add_of_nonneg_right (norm_nonneg B)).trans hAB
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans hA).trans_lt (by linarith [Real.two_le_pi])
  rw [(hasFDerivAt_centeringStep n β B A hd).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hg : ‖gradientMap n (fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) 0 h-
      fderiv ℝ (fderiv ℝ (hamiltonian n β (backgroundConfig n B))) A h)‖≤
      (β*(4096*Real.exp 4*(‖A‖+‖B‖))+128*Real.exp 2)*‖h‖ := by
    apply norm_gradientMap_le n _ (by positivity)
    intro j v
    have hh := hamiltonian_background_hessian_mixed_variation n B hβ0.le hAB h j v
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    change |fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) 0 h (Pi.single j v)-
      fderiv ℝ (fderiv ℝ (hamiltonian n β (backgroundConfig n B))) A h (Pi.single j v)|≤_
    rw [abs_sub_comm]
    exact hh
  have he : h-preconditioner n β (gradientMap n (fderiv ℝ (fderiv ℝ (hamiltonian n β (backgroundConfig n B))) A h))=
      preconditioner n β (gradientMap n (fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) 0 h-
        fderiv ℝ (fderiv ℝ (hamiltonian n β (backgroundConfig n B))) A h)) := by
    rw [map_sub,map_sub,preconditioner_hessian_zero n hβ h]
  change ‖h-preconditioner n β (gradientMap n (fderiv ℝ (fderiv ℝ (hamiltonian n β (backgroundConfig n B))) A h))‖≤_
  rw [he]
  calc
    _ ≤ (3*inverseRowConstant/β)*‖gradientMap n (fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) 0 h-
      fderiv ℝ (fderiv ℝ (hamiltonian n β (backgroundConfig n B))) A h)‖ := norm_preconditioner_apply n hβ _
    _ ≤ (3*inverseRowConstant/β)*((β*(4096*Real.exp 4*(‖A‖+‖B‖))+128*Real.exp 2)*‖h‖) := by gcongr
    _ = _ := by ring

/-! ### Uniform interior center -/

/-- A fixed chart radius for the preconditioned contraction. -/
def centeringRadius : ℝ := min (actionRadius/4) (1/(196608*inverseRowConstant*Real.exp 4))
/-- Coupling threshold for the same contraction, independent of volume. -/
def centeringThreshold : ℝ := max couplingThreshold (3072*inverseRowConstant*Real.exp 2)
/-- Retained-link logarithm radius in the fixed rooted gauge. -/
def backgroundRadius : ℝ := min centeringRadius (centeringRadius/(12288*inverseRowConstant*Real.exp 4))

theorem centeringRadius_pos : 0<centeringRadius := by
  have hC := inverseRowConstant_pos
  have hr := actionRadius_pos
  unfold centeringRadius
  positivity

theorem backgroundRadius_pos : 0<backgroundRadius := by
  have hC := inverseRowConstant_pos
  have hr := centeringRadius_pos
  unfold backgroundRadius
  positivity

theorem centeringRadius_le : centeringRadius≤actionRadius/4 := min_le_left _ _
theorem backgroundRadius_le : backgroundRadius≤centeringRadius := min_le_left _ _

theorem norm_fderiv_centeringStep_small (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius) {A : LogField n} (hA : ‖A‖≤centeringRadius) :
    ‖fderiv ℝ (centeringStep n β B) A‖≤(1:ℝ)/2 := by
  have hb : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hβ0 := couplingThreshold_pos.trans_le hb
  have hC := inverseRowConstant_pos
  have hr := centeringRadius_le
  have hs : ‖A‖+‖B‖≤2*centeringRadius := by have := hB.trans backgroundRadius_le;linarith
  have hAB : ‖A‖+‖B‖≤1 := by have := actionRadius_le_one;linarith
  have ha : (3*inverseRowConstant/β)*(β*(4096*Real.exp 4*(‖A‖+‖B‖)))≤(1:ℝ)/8 := by
    have hc : centeringRadius*(196608*inverseRowConstant*Real.exp 4)≤1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right (actionRadius/4) (1/(196608*inverseRowConstant*Real.exp 4)))
    calc
      _ = 12288*inverseRowConstant*Real.exp 4*(‖A‖+‖B‖) := by field_simp;ring
      _ ≤ 12288*inverseRowConstant*Real.exp 4*(2*centeringRadius) := by gcongr
      _ ≤ _ := by nlinarith only [hc]
  have hj : (3*inverseRowConstant/β)*(128*Real.exp 2)≤(1:ℝ)/8 := by
    have hb' : 3072*inverseRowConstant*Real.exp 2≤β := (le_max_right _ _).trans hβ
    calc
      _ = (384*inverseRowConstant*Real.exp 2)/β := by ring
      _ ≤ _ := (div_le_iff₀ hβ0).mpr (by linarith)
  exact (norm_fderiv_centeringStep_le n hb B hAB).trans (by rw [mul_add];linarith)

theorem centeringStep_lipschitz (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius) :
    LipschitzOnWith (1/2:NNReal) (centeringStep n β B) (Metric.closedBall 0 centeringRadius) := by
  have hr := centeringRadius_le
  have hr1 := actionRadius_le_one
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) _ _ (convex_closedBall _ _)
  · intro A hA
    have hAn : ‖A‖≤centeringRadius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
    apply (hasFDerivAt_centeringStep n β B A _).differentiableAt
    intro l
    have hl := norm_le_pi_norm A l
    linarith [Real.two_le_pi]
  · intro A hA
    have hAn : ‖A‖≤centeringRadius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
    exact_mod_cast norm_fderiv_centeringStep_small n hβ B hB hAn

theorem backgroundRadius_gradient_bound :
    (3072*inverseRowConstant*Real.exp 4)*backgroundRadius≤centeringRadius/4 := by
  have hC := inverseRowConstant_pos
  have hr : backgroundRadius≤centeringRadius/(12288*inverseRowConstant*Real.exp 4) := min_le_right _ _
  have hp := (le_div_iff₀ (by positivity : 0<12288*inverseRowConstant*Real.exp 4)).mp hr
  nlinarith only [hp]

theorem centeringStep_mapsTo (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius) :
    MapsTo (centeringStep n β B) (Metric.closedBall 0 centeringRadius) (Metric.closedBall 0 centeringRadius) := by
  have hb : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hr := centeringRadius_pos
  have hC := inverseRowConstant_pos
  have hrA := centeringRadius_le
  have hr1 := actionRadius_le_one
  have hBr := hB.trans backgroundRadius_le
  have hB1 : ‖B‖≤1 := by linarith
  have hz : (0:LogField n)∈Metric.closedBall 0 centeringRadius := Metric.mem_closedBall_self hr.le
  have hl := centeringStep_lipschitz n hβ B hB
  have hzero := norm_centeringStep_zero n hb B hB1
  have hbg := mul_le_mul_of_nonneg_left hB (by positivity : 0≤3072*inverseRowConstant*Real.exp 4)
  have hzero' : ‖centeringStep n β B 0‖≤centeringRadius/4 := hzero.trans (hbg.trans backgroundRadius_gradient_bound)
  intro A hA
  have hAn : ‖A‖≤centeringRadius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
  have hd := hl.dist_le_mul A hA 0 hz
  simp only [dist_eq_norm,sub_zero,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at hd
  have hh := norm_le_norm_sub_add (centeringStep n β B A) (centeringStep n β B 0)
  change dist (centeringStep n β B A) 0≤centeringRadius
  rw [dist_zero_right]
  linarith

/-- The stationary center exists in the open chart, with a uniform displacement bound. -/
theorem exists_center (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius) :
    ∃ A : LogField n,‖A‖<centeringRadius ∧ logGradient n β (backgroundConfig n B) A=0 ∧
      ‖A‖≤(6144*inverseRowConstant*Real.exp 4)*‖B‖ ∧
      ∀ X : LogField n,‖X‖≤centeringRadius→logGradient n β (backgroundConfig n B) X=0→X=A := by
  have hr := centeringRadius_pos
  have hm := centeringStep_mapsTo n hβ B hB
  have hl := centeringStep_lipschitz n hβ B hB
  have hf : ContractingWith (1/2:NNReal) (hm.restrict (centeringStep n β B) _ _) := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact hl.dist_le_mul x x.2 y y.2
  obtain ⟨A,hA,hfix,_,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hf (Metric.mem_closedBall_self hr.le)
    (edist_ne_top (0:LogField n) _)
  have hAn : ‖A‖≤centeringRadius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
  have hb : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hC := inverseRowConstant_pos
  have hB1 : ‖B‖≤1 := by
    have := hB.trans backgroundRadius_le
    have := centeringRadius_le
    have := actionRadius_le_one
    linarith
  have hd := hl.dist_le_mul A hA 0 (Metric.mem_closedBall_self hr.le)
  have hz := norm_centeringStep_zero n hb B hB1
  have hn := norm_le_norm_sub_add (centeringStep n β B A) (centeringStep n β B 0)
  rw [hfix] at hd hn
  simp only [dist_eq_norm,sub_zero,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at hd
  have hsize : ‖A‖≤(6144*inverseRowConstant*Real.exp 4)*‖B‖ := by linarith
  have hquarter := (mul_le_mul_of_nonneg_left hB (by positivity : 0≤3072*inverseRowConstant*Real.exp 4)).trans backgroundRadius_gradient_bound
  have hinterior : ‖A‖<centeringRadius := by nlinarith only [hsize,hquarter,hr]
  refine ⟨A,hinterior,(centeringStep_fixed_iff n hb B A).mp hfix,hsize,?_⟩
  intro X hX hXzero
  have hfx := (centeringStep_fixed_iff n hb B X).mpr hXzero
  have hd' := hl.dist_le_mul X (by simpa only [Metric.mem_closedBall,dist_zero_right] using hX) A hA
  rw [hfx,hfix] at hd'
  have he : dist X A=0 := by
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at hd'
    nlinarith [dist_nonneg (x := X) (y := A)]
  exact dist_eq_zero.mp he

theorem gradientMap_eq_zero_iff (n : ℕ) (L : LogField n →L[ℝ] ℝ) : gradientMap n L=0 ↔ L=0 := by
  constructor
  · intro hz
    apply ContinuousLinearMap.ext
    intro A
    rw [←ContinuousLinearMap.sum_comp_single ℝ (fun _ : CoTreeLink n => Vector) L A]
    apply Finset.sum_eq_zero
    intro j _
    have hh := gradientMap_inner n L j (A j)
    rw [hz] at hh
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,Pi.zero_apply,inner_zero_left] using hh.symm
  · rintro rfl
    exact map_zero _

theorem logGradient_eq_zero_iff (n : ℕ) (β : ℝ) (c : CoarseConfig n) (A : LogField n) :
    logGradient n β c A=0 ↔ fderiv ℝ (hamiltonian n β c) A=0 := gradientMap_eq_zero_iff n _

/-! ### Actual local analytic dependence on retained fields -/

theorem contDiff_jointAction (n : ℕ) :
    ContDiff ℝ ω (fun BA : Background n × LogField n => action n (backgroundConfig n BA.1) BA.2) := by
  have he : (fun BA : Background n × LogField n => action n (backgroundConfig n BA.1) BA.2)=
      fun BA => ∑ p : Plaquette 4 (doubleIndex n),logarithmicPlaquette
        (backgroundPlaquette n BA.1 p+plaquetteField n p BA.2) := by
    funext BA
    exact action_background_eq_sum n BA.1 BA.2
  rw [he]
  apply ContDiff.sum
  intro p _
  apply contDiff_logarithmicPlaquette.comp
  apply ContDiff.add
  · apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ω (fun BA : Background n × LogField n => backgroundField n BA.1 (linkAt p i))
    fun_prop
  · exact (plaquetteField n p).contDiff.comp contDiff_snd

theorem contDiffAt_jointHamiltonian (n : ℕ) (β : ℝ) (B : Background n) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) :
    ContDiffAt ℝ ω (fun BA : Background n × LogField n => hamiltonian n β (backgroundConfig n BA.1) BA.2) (B,A) := by
  have he : (fun BA : Background n × LogField n => hamiltonian n β (backgroundConfig n BA.1) BA.2)=ᶠ[𝓝 (B,A)]
      (fun BA => β*action n (backgroundConfig n BA.1) BA.2+∑ l : CoTreeLink n,haarPotential (BA.2 l)) := by
    have hs : ∀ l : CoTreeLink n,∀ᶠ BA : Background n × LogField n in 𝓝 (B,A),‖BA.2 l‖<Real.pi :=
      fun l => (isOpen_lt (by fun_prop) continuous_const).mem_nhds (hA l)
    filter_upwards [Filter.eventually_all.mpr hs] with BA hBA
    exact hamiltonian_eq_sum n β _ hBA
  have hj : ContDiffAt ℝ ω (fun BA : Background n × LogField n => ∑ l : CoTreeLink n,haarPotential (BA.2 l)) (B,A) := by
    apply ContDiffAt.sum
    intro l _
    exact ContDiffAt.comp (g := haarPotential) (f := fun BA : Background n × LogField n => BA.2 l)
      (B,A) (contDiffAt_haarPotential (hA l)) (by fun_prop)
  exact ((contDiffAt_const.mul (contDiff_jointAction n).contDiffAt).add hj).congr_of_eventuallyEq he

theorem contDiffAt_jointGradient (n : ℕ) (β : ℝ) (B : Background n) (A : LogField n)
    (hA : ∀ l,‖A l‖<Real.pi) :
    ContDiffAt ℝ ω (fun BA : Background n × LogField n => logGradient n β (backgroundConfig n BA.1) BA.2) (B,A) := by
  classical
  have hj := contDiffAt_jointHamiltonian n β B A hA
  have hf : ContDiffAt ℝ ω
      (fun P : (Background n × LogField n) × LogField n => hamiltonian n β (backgroundConfig n P.1.1) P.2) ((B,A),A) :=
    ContDiffAt.comp (𝕜 := ℝ)
      (g := fun BA : Background n × LogField n => hamiltonian n β (backgroundConfig n BA.1) BA.2)
      (f := fun P : (Background n × LogField n) × LogField n => (P.1.1,P.2))
      ((B,A),A) hj (by fun_prop)
  have hd := ContDiffAt.fderiv (f := fun BA : Background n × LogField n => hamiltonian n β (backgroundConfig n BA.1))
    (g := fun BA => BA.2) hf contDiffAt_snd (by simp : (ω:ℕ∞ω)+1≤ω)
  exact (gradientMap n).contDiff.contDiffAt.comp (B,A) hd

theorem logGradient_fderiv_invertible (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius) {A : LogField n} (hA : ‖A‖≤centeringRadius) :
    (fderiv ℝ (logGradient n β (backgroundConfig n B)) A).IsInvertible := by
  have hd : ∀ l,‖A l‖<Real.pi := by
    intro l
    have hl := norm_le_pi_norm A l
    have hr := centeringRadius_le
    have hr1 := actionRadius_le_one
    linarith [Real.two_le_pi]
  have hg := hasFDerivAt_logGradient n β (backgroundConfig n B) A (contDiffAt_hamiltonian_background n β B hd)
  have hs := hasFDerivAt_centeringStep n β B A hd
  have hn := norm_fderiv_centeringStep_small n hβ B hB hA
  let D := fderiv ℝ (logGradient n β (backgroundConfig n B)) A
  have he : fderiv ℝ (centeringStep n β B) A=1-(preconditioner n β).comp D := by
    dsimp [D]
    rw [hg.fderiv,hs.fderiv]
  have hi : Function.Injective D := by
    intro x y hxy
    have hz : D (x-y)=0 := by rw [map_sub,hxy,sub_self]
    have hstep : fderiv ℝ (centeringStep n β B) A (x-y)=x-y := by
      rw [he]
      simp only [sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,hz,map_zero,sub_zero]
    have hnorm := (fderiv ℝ (centeringStep n β B) A).le_opNorm (x-y)
    rw [hstep] at hnorm
    have hb := mul_le_mul_of_nonneg_right hn (norm_nonneg (x-y))
    have hzero : ‖x-y‖=0 := by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hker : D.ker=⊥ := LinearMap.ker_eq_bot.mpr hi
  have hsurj : D.range=⊤ := LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi)
  exact ⟨ContinuousLinearEquiv.ofBijective D hker hsurj,ContinuousLinearEquiv.coe_ofBijective D hker hsurj⟩

/-- Local real analyticity; no volume-independent neighborhood size is asserted here. -/
theorem exists_analytic_center (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius) :
    ∃ A : LogField n,‖A‖<centeringRadius ∧
      fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A=0 ∧
      ‖A‖≤(6144*inverseRowConstant*Real.exp 4)*‖B‖ ∧
      ∃ ψ : Background n → LogField n,ψ B=A ∧ ContDiffAt ℝ ω ψ B ∧
        ∀ᶠ B' in 𝓝 B,fderiv ℝ (hamiltonian n β (backgroundConfig n B')) (ψ B')=0 := by
  obtain ⟨A,hA,hzero,hsize,_⟩ := exists_center n hβ B hB
  have hd : ∀ l,‖A l‖<Real.pi := by
    intro l
    have hl := norm_le_pi_norm A l
    have hr := centeringRadius_le
    have hr1 := actionRadius_le_one
    linarith [Real.two_le_pi]
  let F := fun BA : Background n × LogField n => logGradient n β (backgroundConfig n BA.1) BA.2
  have hj : ContDiffAt ℝ ω F (B,A) := contDiffAt_jointGradient n β B A hd
  have hinc : HasFDerivAt (fun X : LogField n => (B,X))
      (ContinuousLinearMap.inr ℝ (Background n) (LogField n)) A := by
    convert! (hasFDerivAt_const B A).prodMk (hasFDerivAt_id A) using 1
  have hc := hj.differentiableAt (by simp) |>.hasFDerivAt.comp A hinc
  have he : fderiv ℝ (logGradient n β (backgroundConfig n B)) A=
      (fderiv ℝ F (B,A)).comp (ContinuousLinearMap.inr ℝ (Background n) (LogField n)) := hc.fderiv
  have hinv : ((fderiv ℝ F (B,A)).comp (ContinuousLinearMap.inr ℝ (Background n) (LogField n))).IsInvertible := by
    rw [←he]
    exact logGradient_fderiv_invertible n hβ B hB hA.le
  let ψ := hj.implicitFunction (by simp) hinv
  have hψ : ψ B=A := hj.implicitFunction_apply_self (by simp) hinv
  have hψc : ContDiffAt ℝ ω ψ B := hj.contDiffAt_implicitFunction (by simp) hinv
  have hψeq := hj.eventually_apply_implicitFunction (by simp) hinv
  refine ⟨A,hA,(logGradient_eq_zero_iff n β _ A).mp hzero,hsize,ψ,hψ,hψc,?_⟩
  filter_upwards [hψeq] with B' hB'
  apply (logGradient_eq_zero_iff n β _ (ψ B')).mp
  exact hB'.trans hzero

/-! ### Quadratic growth about the background center -/

private theorem norm_line_le {n : ℕ} {A X : LogField n} {r t : ℝ} (hA : ‖A‖≤r) (hX : ‖X‖≤r)
    (ht : t∈Icc (0:ℝ) 1) : ‖A+t • (X-A)‖≤r := by
  have hc := (convex_closedBall (0:LogField n) r)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hX)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
  have he : (1-t) • A+t • X=A+t • (X-A) := by module
  rw [he] at hc
  simpa only [Metric.mem_closedBall,dist_zero_right] using hc

private theorem quadratic_lower_of_hessian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (a h : V) (K : ℝ)
    (hf : ∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ω f (a+t • h))
    (hh : ∀ t∈Icc (0:ℝ) 1,K ≤ iteratedFDeriv ℝ 2 f (a+t • h) (fun _ => h)) :
    f a+fderiv ℝ f a h+K/2≤f (a+h) := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := f) (x := a) (y := h)
    (fun t ht => (hf t ht).of_le (by simp))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.cast_one,
    inv_one,iteratedFDeriv_zero_apply,Nat.factorial_one,iteratedFDeriv_one_apply,pow_one,smul_eq_mul] at ht
  have hc : ContinuousOn (fun t : ℝ => (1-t)*iteratedFDeriv ℝ 2 f (a+t • h) (fun _ => h)) (Icc 0 1) := by
    intro t ht
    have hp : DifferentiableAt ℝ (fun x : V => iteratedFDeriv ℝ 2 f x (fun _ => h)) (a+t • h) :=
      ((hf t ht).differentiableAt_iteratedFDeriv (by decide : (2:ℕ∞ω)<ω)).continuousMultilinear_apply_const (fun _ : Fin 2 => h)
    exact ((continuousAt_const.sub continuousAt_id).mul
      (ContinuousAt.comp (f := fun t : ℝ => a+t • h) hp.continuousAt (by fun_prop))).continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => (1-t)*iteratedFDeriv ℝ 2 f (a+t • h) (fun _ => h)) volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  have hk : Continuous (fun t : ℝ => (1-t)*K) := by fun_prop
  have hb := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    (hk.intervalIntegrable 0 1) hi (fun t ht => mul_le_mul_of_nonneg_left (hh t ht) (sub_nonneg.mpr ht.2))
  have heint : (∫ t : ℝ in 0..1,(1-t)*K)=K/2 := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun t : ℝ => t) (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)]
    norm_num
    ring
  rw [heint] at hb
  linarith only [ht,hb]

theorem hamiltonian_background_taylor_lower (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (B : Background n) {r : ℝ} (hr : r+‖B‖≤actionRadius)
    {A X : LogField n} (hA : ‖A‖≤r) (hX : ‖X‖≤r) :
    hamiltonian n β (backgroundConfig n B) A+
      fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A (X-A)+
      (β/32768)*(∑ l : CoTreeLink n,‖(X-A) l‖^2)≤hamiltonian n β (backgroundConfig n B) X := by
  have hnorm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖A+t • (X-A)‖+‖B‖≤actionRadius :=
    by
      have hline : ‖A+t • (X-A)‖≤r := norm_line_le (n := n) (A := A) (X := X) (r := r) (t := t) hA hX ht
      linarith only [hline,hr]
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ContDiffAt ℝ ω (hamiltonian n β (backgroundConfig n B)) (A+t • (X-A)) := by
    apply contDiffAt_hamiltonian_background n β B
    intro l
    have hl := norm_le_pi_norm (A+t • (X-A)) l
    have hh := hnorm t ht
    have hb := norm_nonneg B
    have hr1 := actionRadius_le_one
    linarith [Real.two_le_pi]
  have hh := quadratic_lower_of_hessian (hamiltonian n β (backgroundConfig n B)) A (X-A)
    ((β/16384)*(∑ l : CoTreeLink n,‖(X-A) l‖^2)) hd
    (fun t ht => hamiltonian_background_hessian_coercive n B hβ (hnorm t ht) (X-A))
  have he : A+(X-A)=X := by module
  rw [he] at hh
  convert! hh using 1; ring

theorem hamiltonian_background_minimum (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (B : Background n) {r : ℝ} (hr : r+‖B‖≤actionRadius)
    {A : LogField n} (hA : ‖A‖≤r) (hcrit : fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A=0) :
    IsMinOn (hamiltonian n β (backgroundConfig n B)) (Metric.closedBall 0 r) A := by
  intro X hX
  have hXn : ‖X‖≤r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hX
  have hl := hamiltonian_background_taylor_lower n hβ B hr hA hXn
  rw [hcrit,zero_apply,add_zero] at hl
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hp : 0≤(β/32768)*(∑ l : CoTreeLink n,‖(X-A) l‖^2) := by positivity
  exact (le_add_of_nonneg_right hp).trans hl

/-- Strict quadratic growth identifies the only minimum on the closed chart. -/
theorem hamiltonian_background_minimum_unique (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (B : Background n) {r : ℝ} (hr : r+‖B‖≤actionRadius)
    {A X : LogField n} (hA : ‖A‖≤r) (hX : ‖X‖≤r)
    (hcrit : fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A=0) :
    hamiltonian n β (backgroundConfig n B) X=hamiltonian n β (backgroundConfig n B) A ↔ X=A := by
  constructor
  · intro he
    have hh := hamiltonian_background_taylor_lower n hβ B hr hA hX
    rw [hcrit,zero_apply,add_zero,he] at hh
    have hb := couplingThreshold_pos.trans_le hβ
    have hs : (∑ l : CoTreeLink n,‖(X-A) l‖^2)≤0 := by nlinarith only [hh,hb]
    funext l
    have hl : ‖(X-A) l‖^2≤∑ k : CoTreeLink n,‖(X-A) k‖^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖(X-A) k‖) (Finset.mem_univ l)
    have hz : ‖(X-A) l‖=0 := by nlinarith [norm_nonneg ((X-A) l)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · rintro rfl
    rfl

/-- An actual interior minimum and its local analytic continuation, with constants
fixed before the volume and retained background. The background condition is on
link logarithms in the chosen gauge, not only on plaquette holonomies. -/
theorem exists_analytic_minimum (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius) :
    ∃ A : LogField n,‖A‖<centeringRadius ∧
      fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A=0 ∧
      ‖A‖≤(6144*inverseRowConstant*Real.exp 4)*‖B‖ ∧
      IsMinOn (hamiltonian n β (backgroundConfig n B)) (Metric.closedBall 0 centeringRadius) A ∧
      (∀ X : LogField n,‖X‖≤centeringRadius→
        (hamiltonian n β (backgroundConfig n B) X=hamiltonian n β (backgroundConfig n B) A ↔ X=A)) ∧
      ∃ ψ : Background n → LogField n,ψ B=A ∧ ContDiffAt ℝ ω ψ B ∧
        ∀ᶠ B' in 𝓝 B,fderiv ℝ (hamiltonian n β (backgroundConfig n B')) (ψ B')=0 := by
  obtain ⟨A,hA,hcrit,hsize,hbranch⟩ := exists_analytic_center n hβ B hB
  have hb : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hr : centeringRadius+‖B‖≤actionRadius := by
    have hBr := hB.trans backgroundRadius_le
    have hr := centeringRadius_le
    have hp := actionRadius_pos
    linarith only [hBr,hr,hp]
  exact ⟨A,hA,hcrit,hsize,hamiltonian_background_minimum n hb B hr hA.le hcrit,
    fun X hX => hamiltonian_background_minimum_unique n hb B hr hA.le hX hcrit,hbranch⟩

/-! ## Centered nonlinear remainder including Haar volume -/

private theorem cubic_remainder_of_third_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (a h : V) (K : ℝ)
    (hf : ∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ω f (a+t • h))
    (hh : ∀ t∈Icc (0:ℝ) 1,|iteratedFDeriv ℝ 3 f (a+t • h) (fun _ => h)|≤K) :
    |f (a+h)-f a-fderiv ℝ f a h-iteratedFDeriv ℝ 2 f a (fun _ => h)/2|≤K/6 := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := f) (x := a) (y := h)
    (fun t ht => (hf t ht).of_le (by simp))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.cast_one,
    inv_one,iteratedFDeriv_zero_apply,Nat.factorial_one,iteratedFDeriv_one_apply,smul_eq_mul] at ht
  norm_num only [Nat.factorial] at ht
  have hc : ContinuousOn (fun t : ℝ => (1-t)^2*iteratedFDeriv ℝ 3 f (a+t • h) (fun _ => h)) (Icc 0 1) := by
    intro t ht
    have hp : DifferentiableAt ℝ (fun x : V => iteratedFDeriv ℝ 3 f x (fun _ => h)) (a+t • h) :=
      ((hf t ht).differentiableAt_iteratedFDeriv (by decide : (3:ℕ∞ω)<ω)).continuousMultilinear_apply_const (fun _ : Fin 3 => h)
    exact (((continuousAt_const.sub continuousAt_id).pow 2).mul
      (ContinuousAt.comp (f := fun t : ℝ => a+t • h) hp.continuousAt (by fun_prop))).continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => (1-t)^2*iteratedFDeriv ℝ 3 f (a+t • h) (fun _ => h)) volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  have he (c : ℝ) : (∫ t : ℝ in 0..1,(1-t)^2*c)=c/3 := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^2) 1]
    norm_num
    ring
  have hk : Continuous (fun t : ℝ => (1-t)^2*K) := by fun_prop
  have hn : Continuous (fun t : ℝ => (1-t)^2*(-K)) := by fun_prop
  have hupper := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    hi (hk.intervalIntegrable 0 1)
    (fun t ht => mul_le_mul_of_nonneg_left (abs_le.mp (hh t ht)).2 (sq_nonneg (1-t)))
  have hlower := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    (hn.intervalIntegrable 0 1) hi
    (fun t ht => mul_le_mul_of_nonneg_left (abs_le.mp (hh t ht)).1 (sq_nonneg (1-t)))
  rw [he] at hupper hlower
  rw [abs_le]
  constructor <;> linarith only [ht,hupper,hlower]

/-- The third action variation pays local plaquette incidence, with no volume factor. -/
theorem action_background_third_bound (n : ℕ) (B : Background n) {A : LogField n}
    (hAB : ‖A‖+‖B‖≤1) (h : LogField n) :
    |iteratedFDeriv ℝ 3 (action n (backgroundConfig n B)) A (fun _ => h)|≤
      4096*Real.exp 4*‖h‖*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hp (p : Plaquette 4 (doubleIndex n)) :
      |iteratedFDeriv ℝ 3 logarithmicPlaquette
        (backgroundPlaquette n B p+plaquetteField n p A) (fun _ => plaquetteField n p h)|≤
        64*Real.exp 4*‖h‖*‖plaquetteField n p h‖^2 := by
    have hn := (norm_backgroundPlaquette_add_le n B A p).trans hAB
    have hb : ‖iteratedFDeriv ℝ 3 logarithmicPlaquette
        (backgroundPlaquette n B p+plaquetteField n p A)‖≤64*Real.exp 4 := by
      refine (norm_iteratedFDeriv_logarithmicPlaquette (by decide : 3≠0) _).trans ?_
      norm_num only
      gcongr
      linarith only [hn]
    have hh := (iteratedFDeriv ℝ 3 logarithmicPlaquette
      (backgroundPlaquette n B p+plaquetteField n p A)).le_of_opNorm_le hb
      (fun _ : Fin 3 => plaquetteField n p h)
    simp only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
    refine hh.trans ?_
    calc
      _ = (64*Real.exp 4)*‖plaquetteField n p h‖*‖plaquetteField n p h‖^2 := by ring
      _ ≤ _ := by gcongr;exact norm_plaquetteField_apply_le n p h
  rw [iteratedFDeriv_action_background]
  simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n),|iteratedFDeriv ℝ 3 logarithmicPlaquette
        (backgroundPlaquette n B p+plaquetteField n p A) (fun _ => plaquetteField n p h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (64*Real.exp 4*‖h‖)*(∑ p : Plaquette 4 (doubleIndex n),‖plaquetteField n p h‖^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p _ => hp p)
    _ ≤ (64*Real.exp 4*‖h‖)*(64*∑ l : CoTreeLink n,‖h l‖^2) := by
      gcongr
      exact sum_plaquetteField_square_le n h
    _ = _ := by ring

theorem haar_third_form_bound (n : ℕ) {A : LogField n} (hA : ‖A‖≤1) (h : LogField n) :
    |∑ l : CoTreeLink n,iteratedFDeriv ℝ 3 haarPotential (A l) (fun _ => h l)|≤
      2048*Real.exp 3*‖h‖*(∑ l : CoTreeLink n,‖h l‖^2) := by
  calc
    _ ≤ ∑ l : CoTreeLink n,|iteratedFDeriv ℝ 3 haarPotential (A l) (fun _ => h l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : CoTreeLink n,2048*Real.exp 3*‖h‖*‖h l‖^2 := by
      apply Finset.sum_le_sum
      intro l _
      have hh := (iteratedFDeriv ℝ 3 haarPotential (A l)).le_of_opNorm_le
        (norm_haarPotential_third_le ((norm_le_pi_norm A l).trans hA)) (fun _ : Fin 3 => h l)
      simp only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
      refine hh.trans ?_
      calc
        _ = 2048*Real.exp 3*‖h l‖*‖h l‖^2 := by ring
        _ ≤ _ := by gcongr;exact norm_le_pi_norm h l
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem hamiltonian_background_third_bound (n : ℕ) (B : Background n) {β : ℝ} (hβ : 0≤β)
    {A : LogField n} (hAB : ‖A‖+‖B‖≤1) (h : LogField n) :
    |iteratedFDeriv ℝ 3 (hamiltonian n β (backgroundConfig n B)) A (fun _ => h)|≤
      (4096*β*Real.exp 4+2048*Real.exp 3)*‖h‖*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hA : ‖A‖≤1 := (le_add_of_nonneg_right (norm_nonneg B)).trans hAB
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans hA).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian_background n β B A 3 hd]
  simp only [add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  calc
    _ ≤ |β*iteratedFDeriv ℝ 3 (action n (backgroundConfig n B)) A (fun _ => h)|+
        |∑ l : CoTreeLink n,iteratedFDeriv ℝ 3 haarPotential (A l) (fun _ => h l)| := abs_add_le _ _
    _ ≤ β*(4096*Real.exp 4*‖h‖*(∑ l : CoTreeLink n,‖h l‖^2))+
        2048*Real.exp 3*‖h‖*(∑ l : CoTreeLink n,‖h l‖^2) := by
      rw [abs_mul,abs_of_nonneg hβ]
      exact add_le_add (mul_le_mul_of_nonneg_left (action_background_third_bound n B hAB h) hβ)
        (haar_third_form_bound n hA h)
    _ = _ := by ring

/-- Taylor comparison for the full normalized-Haar Hamiltonian, including its linear term. -/
theorem hamiltonian_background_cubic_remainder (n : ℕ) {β : ℝ} (hβ : 1≤β)
    (B : Background n) {r : ℝ} (hr : r+‖B‖≤1)
    {A X : LogField n} (hA : ‖A‖≤r) (hX : ‖X‖≤r) :
    |hamiltonian n β (backgroundConfig n B) X-hamiltonian n β (backgroundConfig n B) A-
      fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A (X-A)-
      iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => X-A)/2|≤
      1024*β*Real.exp 4*‖X-A‖*(∑ l : CoTreeLink n,‖(X-A) l‖^2) := by
  have hβ0 : 0≤β := (by norm_num : (0:ℝ)≤1).trans hβ
  have hnorm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖A+t • (X-A)‖+‖B‖≤1 := by
    have hn : ‖A+t • (X-A)‖≤r := norm_line_le (n := n) (A := A) (X := X) (r := r) (t := t) hA hX ht
    linarith only [hn,hr]
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ContDiffAt ℝ ω (hamiltonian n β (backgroundConfig n B)) (A+t • (X-A)) := by
    apply contDiffAt_hamiltonian_background n β B
    intro l
    have hl := norm_le_pi_norm (A+t • (X-A)) l
    have hn := hnorm t ht
    have hb := norm_nonneg B
    linarith [Real.two_le_pi]
  have he34 : Real.exp 3≤Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
  have hβexp : Real.exp 4≤β*Real.exp 4 := by simpa using mul_le_mul_of_nonneg_right hβ (Real.exp_pos 4).le
  have hcoef : 4096*β*Real.exp 4+2048*Real.exp 3≤6144*β*Real.exp 4 := by
    nlinarith only [he34,hβexp]
  have hh := cubic_remainder_of_third_bound (hamiltonian n β (backgroundConfig n B)) A (X-A)
    (6144*β*Real.exp 4*‖X-A‖*(∑ l : CoTreeLink n,‖(X-A) l‖^2)) hd (fun t ht =>
      (hamiltonian_background_third_bound n B hβ0 (hnorm t ht) (X-A)).trans
        (by gcongr))
  have he : A+(X-A)=X := by module
  rw [he] at hh
  convert! hh using 1;ring

/-- At a true stationary center, the remaining action comparison is cubic in the displacement. -/
theorem hamiltonian_background_centered_cubic_remainder (n : ℕ) {β : ℝ} (hβ : 1≤β)
    (B : Background n) {r : ℝ} (hr : r+‖B‖≤1)
    {A X : LogField n} (hA : ‖A‖≤r) (hX : ‖X‖≤r)
    (hcrit : fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A=0) :
    |hamiltonian n β (backgroundConfig n B) X-hamiltonian n β (backgroundConfig n B) A-
      iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => X-A)/2|≤
      1024*β*Real.exp 4*‖X-A‖*(∑ l : CoTreeLink n,‖(X-A) l‖^2) := by
  simpa only [hcrit,zero_apply,sub_zero] using hamiltonian_background_cubic_remainder n hβ B hr hA hX

theorem centered_remainder_le_half_quadratic (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius)
    {A X : LogField n} (hA : ‖A‖≤centeringRadius) (hX : ‖X‖≤centeringRadius)
    (hcrit : fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A=0) :
    |hamiltonian n β (backgroundConfig n B) X-hamiltonian n β (backgroundConfig n B) A-
      iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => X-A)/2|≤
      iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => X-A)/4 := by
  have hb : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hβ0 := couplingThreshold_pos.trans_le hb
  have hβ1 : 1≤β := by
    have he : 1≤Real.exp 2 := Real.one_le_exp (by norm_num)
    dsimp [couplingThreshold] at hb
    nlinarith only [hb,he]
  have hBr := hB.trans backgroundRadius_le
  have hrc := centeringRadius_le
  have hr1 := actionRadius_le_one
  have hrpos := actionRadius_pos
  have hr : centeringRadius+‖B‖≤1 := by linarith only [hBr,hrc,hr1]
  have hAB : ‖A‖+‖B‖≤actionRadius := by linarith only [hBr,hrc,hA,hrpos]
  have hd : 2*‖X-A‖≤actionRadius := by
    have hn := norm_sub_le X A
    linarith only [hn,hA,hX,hrc]
  have hd' : (1024*Real.exp 4)*‖X-A‖≤(1:ℝ)/65536 := by
    rw [actionRadius] at hd
    have hh := (le_div_iff₀ (by positivity : 0<33554432*Real.exp 4)).mp hd
    nlinarith only [hh]
  have hs : 0≤∑ l : CoTreeLink n,‖(X-A) l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hc := hamiltonian_background_hessian_coercive n B hb hAB (X-A)
  calc
    _ ≤ 1024*β*Real.exp 4*‖X-A‖*(∑ l : CoTreeLink n,‖(X-A) l‖^2) :=
      hamiltonian_background_centered_cubic_remainder n hβ1 B hr hA hX hcrit
    _ = β*((1024*Real.exp 4)*‖X-A‖)*(∑ l : CoTreeLink n,‖(X-A) l‖^2) := by ring
    _ ≤ β*((1:ℝ)/65536)*(∑ l : CoTreeLink n,‖(X-A) l‖^2) := by gcongr
    _ ≤ _ := by linarith only [hc]

/-- Pointwise quadratic domination on the centering chart. The bounds do not compare normalizers. -/
theorem hamiltonian_background_quadratic_sandwich (n : ℕ) {β : ℝ} (hβ : centeringThreshold≤β)
    (B : Background n) (hB : ‖B‖≤backgroundRadius)
    {A X : LogField n} (hA : ‖A‖≤centeringRadius) (hX : ‖X‖≤centeringRadius)
    (hcrit : fderiv ℝ (hamiltonian n β (backgroundConfig n B)) A=0) :
    hamiltonian n β (backgroundConfig n B) A+
        iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => X-A)/4 ≤
      hamiltonian n β (backgroundConfig n B) X ∧
    hamiltonian n β (backgroundConfig n B) X ≤ hamiltonian n β (backgroundConfig n B) A+
        3*iteratedFDeriv ℝ 2 (hamiltonian n β (backgroundConfig n B)) A (fun _ => X-A)/4 := by
  have hh := abs_le.mp (centered_remainder_le_half_quadratic n hβ B hB hA hX hcrit)
  constructor <;> linarith only [hh.1,hh.2]


/-! ## Fluctuations of local Wilson observables -/

lemma plaquetteTangent_halfTurn (i : Fin 3) (A : PlaquetteVector) (j : Fin 4) :
    plaquetteTangent j (fun k => halfTurn i (A k))=quaternionHalfTurn i (plaquetteTangent j A) := by
  fin_cases j <;> simp [plaquetteTangent,←imaginary_halfTurn]

lemma logarithmicPlaquette_halfTurn (i : Fin 3) (A : PlaquetteVector) :
    logarithmicPlaquette (fun j => halfTurn i (A j))=logarithmicPlaquette A := by
  simp only [logarithmicPlaquette,orderedExpProduct,plaquetteTangent_halfTurn,
    ←quaternionHalfTurn_exp,←map_mul,realCLM_apply,quaternionHalfTurn_re]

lemma extendField_halfTurn (n : ℕ) (i : Fin 3) (A : LogField n) (l : Link 4 (doubleIndex n)) :
    extendField n (fun k => halfTurn i (A k)) l=halfTurn i (extendField n A l) := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (j|j)|j
  · simp only [blockIndexEquiv_first,extendField_first,map_zero]
  · simp only [blockIndexEquiv_second,extendField_second,map_zero]
  · simp only [blockIndexEquiv_unused,extendField_unused]
    split_ifs <;> simp

lemma plaquetteField_halfTurn (n : ℕ) (i : Fin 3) (A : LogField n) (p : Plaquette 4 (doubleIndex n)) :
    plaquetteField n p (fun k => halfTurn i (A k))=fun j => halfTurn i (plaquetteField n p A j) := by
  funext j
  exact extendField_halfTurn n i A _

lemma action_halfTurn (n : ℕ) (i : Fin 3) (A : LogField n) :
    action n 1 (fun k => halfTurn i (A k))=action n 1 A := by
  simp only [action_identity_eq_sum,plaquetteField_halfTurn,logarithmicPlaquette_halfTurn]

lemma hamiltonian_halfTurn (n : ℕ) (β : ℝ) (i : Fin 3) (A : LogField n) :
    hamiltonian n β 1 (fun k => halfTurn i (A k))=hamiltonian n β 1 A := by
  simp only [hamiltonian,action_halfTurn,productJacobian,haarJacobian,LinearIsometryEquiv.norm_map]


/-- Simultaneous rotation of every logarithmic co-tree field. -/
def fieldHalfTurn (n : ℕ) (i : Fin 3) : LogField n ≃L[ℝ] LogField n :=
  piHalfTurn i

@[simp] lemma fieldHalfTurn_apply (n : ℕ) (i : Fin 3) (A : LogField n) (l : CoTreeLink n) :
    fieldHalfTurn n i A l=halfTurn i (A l) := rfl

lemma norm_fieldHalfTurn (n : ℕ) (i : Fin 3) (A : LogField n) : ‖fieldHalfTurn n i A‖=‖A‖ :=
  norm_piHalfTurn i A

lemma measurePreserving_fieldHalfTurn (n : ℕ) (i : Fin 3) : MeasurePreserving (fieldHalfTurn n i) :=
  measurePreserving_piHalfTurn i

lemma measurePreserving_fieldHalfTurn_ball (n : ℕ) (i : Fin 3) (r : ℝ) :
    MeasurePreserving (fieldHalfTurn n i)
      (volume.restrict (Metric.ball 0 r)) (volume.restrict (Metric.ball 0 r)) :=
  measurePreserving_piHalfTurn_ball i r

/-- The actual identity-background chart law is invariant under simultaneous coordinate half-turns. -/
theorem measurePreserving_fieldHalfTurn_smallFieldLaw (n : ℕ) (β : ℝ) (i : Fin 3)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    MeasurePreserving (fieldHalfTurn n i) (smallFieldLaw n β r) (smallFieldLaw n β r) := by
  rw [smallFieldLaw_eq_tilted n β hr hrπ]
  have h := measurePreserving_tilted_equiv (fieldHalfTurn n i).toHomeomorph.toMeasurableEquiv
    (measurePreserving_fieldHalfTurn_ball n i r) (hamiltonian n β 1)
  have he : (fun A => -hamiltonian n β 1 ((fieldHalfTurn n i).toHomeomorph.toMeasurableEquiv A))=
      (fun A => -hamiltonian n β 1 A) := by
    funext A
    exact congrArg Neg.neg (hamiltonian_halfTurn n β i A)
  rw [he] at h
  exact h

/-- Zero coordinate means follow from the actual noncommutative Wilson symmetry. -/
theorem smallFieldLaw_coordinate_integral_eq_zero (n : ℕ) (β : ℝ)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (l : CoTreeLink n) (j : Fin 3) :
    (∫ A : LogField n,A l j ∂smallFieldLaw n β r)=0 := by
  obtain ⟨i,hi⟩ := exists_ne j
  have h := (measurePreserving_fieldHalfTurn_smallFieldLaw n β i hr hrπ).integral_comp
    (fieldHalfTurn n i).toHomeomorph.measurableEmbedding (fun A : LogField n => A l j)
  have he : (fun A : LogField n => fieldHalfTurn n i A l j)=(fun A : LogField n => -A l j) := by
    funext A
    simp only [fieldHalfTurn_apply,halfTurn_apply,axisSign,ite_eq_right (Ne.symm hi),neg_one_mul]
  rw [he,integral_neg] at h
  linarith


/-- Continuous observables have all finite moments on the conditioned compact chart. -/
theorem smallFieldLaw_memLp {V : Type*} [NormedAddCommGroup V]
    (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (F : LogField n → V) (hF : Continuous F) (p : ℝ≥0∞) : MemLp F p (smallFieldLaw n β r) := by
  have := smallFieldLaw_probability n β hr hrπ
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : LogField n) r).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [smallFieldLaw_ae_ball n β r] with A hA
  exact hC A (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA.le)

/-- The explicit identity-background second moment, uniform in volume and link. -/
theorem smallFieldLaw_link_secondMoment_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (l : CoTreeLink n) :
    β*(∫ A : LogField n,‖A l‖^2 ∂smallFieldLaw n β r)≤49152 := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have := smallFieldLaw_probability n β hr hrπ
  have hb (j : Fin 3) : β*(∫ A : LogField n,(A l j)^2 ∂smallFieldLaw n β r)≤16384 := by
    have h := smallFieldLaw_coordinate_variance_le n hβ hr hrr l j
    have hm : Measurable (fun A : LogField n => A l j) := (blockCoordinate l j).continuous.measurable
    rw [_root_.ProbabilityTheory.variance_of_integral_eq_zero
      hm.aemeasurable
      (smallFieldLaw_coordinate_integral_eq_zero n β hr hrπ l j)] at h
    have hh := (le_div_iff₀ hβ0).mp h
    nlinarith
  have hi (j : Fin 3) : Integrable (fun A : LogField n => (A l j)^2) (smallFieldLaw n β r) :=
    (smallFieldLaw_memLp n β hr hrπ (fun A => (A l j)^2) (by fun_prop) 1).integrable le_rfl
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun j _ => hi j),Finset.mul_sum]
  calc
    _ ≤ ∑_j : Fin 3,(16384:ℝ) := Finset.sum_le_sum (fun j _ => hb j)
    _ = _ := by norm_num

lemma logarithmicPlaquette_nonneg (A : PlaquetteVector) : 0≤logarithmicPlaquette A := by
  rw [logarithmicPlaquette_eq]
  exact (SU2WilsonBlockIntegration.potential_bounds _).1

lemma logarithmicPlaquette_fderiv_zero : fderiv ℝ logarithmicPlaquette 0=0 := by
  have hm : IsLocalMin logarithmicPlaquette 0 := by
    apply Filter.Eventually.of_forall
    intro A
    rw [logarithmicPlaquette_zero]
    exact logarithmicPlaquette_nonneg A
  exact hm.fderiv_eq_zero

lemma norm_logarithmicPlaquette_fderiv_le {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖fderiv ℝ logarithmicPlaquette A‖≤16*Real.exp 4*‖A‖ := by
  have hz : iteratedFDeriv ℝ 1 logarithmicPlaquette 0=0 := by
    ext m
    simp only [iteratedFDeriv_one_apply,logarithmicPlaquette_fderiv_zero,zero_apply]
  have h := logarithmicPlaquette_gradient_variation hA
  rwa [hz,sub_zero,norm_iteratedFDeriv_one] at h

/-- The actual plaquette action expressed on the rooted logarithmic fiber. -/
def plaquetteAction (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (A : LogField n) : ℝ :=
  logarithmicPlaquette (plaquetteField n p A)

lemma contDiff_plaquetteAction (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    ContDiff ℝ ω (plaquetteAction n p) :=
  contDiff_logarithmicPlaquette.comp (plaquetteField n p).contDiff

lemma norm_plaquetteAction_fderiv_le (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    {A : LogField n} (hA : ‖A‖≤1) :
    ‖fderiv ℝ (plaquetteAction n p) A‖≤16*Real.exp 4*‖plaquetteField n p A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  unfold plaquetteAction
  rw [fderiv_comp_linear_apply logarithmicPlaquette
    (contDiff_logarithmicPlaquette.of_le (by simp)) (plaquetteField n p)]
  exact ((fderiv ℝ logarithmicPlaquette (plaquetteField n p A)).le_opNorm _).trans
    (mul_le_mul (norm_logarithmicPlaquette_fderiv_le ((norm_plaquetteField_apply_le n p A).trans hA))
      (norm_plaquetteField_apply_le n p w) (norm_nonneg _) (by positivity))

/-- A smooth majorant involving only the four actual plaquette links. -/
def plaquetteGradientMajorant (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (A : LogField n) : ℝ :=
  (16*Real.exp 4)^2*(∑j : Fin 4,‖plaquetteField n p A j‖^2)

lemma contDiff_plaquetteGradientMajorant (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    ContDiff ℝ 2 (plaquetteGradientMajorant n p) := by
  unfold plaquetteGradientMajorant
  apply contDiff_const.mul
  apply ContDiff.sum
  intro j _
  exact (contDiff_norm_sq ℝ).comp
    (((ContinuousLinearMap.proj j : PlaquetteVector →L[ℝ] Vector).comp (plaquetteField n p)).contDiff)

lemma plaquetteAction_gradient_le (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    {A : LogField n} (hA : ‖A‖≤1) :
    (∑i : CoTreeLink n × Fin 3,
      (fderiv ℝ (plaquetteAction n p) A (blockCoordinates (Pi.single i 1)))^2)≤
      plaquetteGradientMajorant n p A := by
  apply (sum_blockBasis_sq_le_opNorm_sq (fderiv ℝ (plaquetteAction n p) A)).trans
  have h := norm_plaquetteAction_fderiv_le n p hA
  calc
    _ ≤ (16*Real.exp 4*‖plaquetteField n p A‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    _ = (16*Real.exp 4)^2*‖plaquetteField n p A‖^2 := mul_pow _ _ 2
    _ ≤ _ := mul_le_mul_of_nonneg_left (pi_norm_sq_le_sum_sq (plaquetteField n p A)) (sq_nonneg _)


theorem smallFieldLaw_extendField_secondMoment_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (l : Link 4 (doubleIndex n)) :
    β*(∫ A : LogField n,‖extendField n A l‖^2 ∂smallFieldLaw n β r)≤49152 := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (j|j)|j
  · simp only [blockIndexEquiv_first,extendField_first,norm_zero,zero_pow (by decide : 2≠0),
      integral_zero,mul_zero]
    norm_num
  · simp only [blockIndexEquiv_second,extendField_second,norm_zero,zero_pow (by decide : 2≠0),
      integral_zero,mul_zero]
    norm_num
  · rw [blockIndexEquiv_unused]
    by_cases hj : IsTree j.val
    · simp only [extendField_unused,dite_eq_left hj,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero]
      norm_num
    · simpa only [extendField_unused,dite_eq_right hj] using smallFieldLaw_link_secondMoment_le n hβ hr hrr ⟨j,hj⟩

theorem smallFieldLaw_plaquetteGradientMajorant_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (p : Plaquette 4 (doubleIndex n)) :
    β*(∫ A : LogField n,plaquetteGradientMajorant n p A ∂smallFieldLaw n β r)≤
      (16*Real.exp 4)^2*196608 := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have := smallFieldLaw_probability n β hr hrπ
  have hi (j : Fin 4) : Integrable (fun A : LogField n => ‖plaquetteField n p A j‖^2)
      (smallFieldLaw n β r) :=
    (smallFieldLaw_memLp n β hr hrπ _ (by fun_prop) 1).integrable le_rfl
  simp_rw [plaquetteGradientMajorant]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ = (16*Real.exp 4)^2*(∑j : Fin 4,β*(∫ A : LogField n,‖plaquetteField n p A j‖^2 ∂smallFieldLaw n β r)) := by
      rw [←Finset.mul_sum]
      ring
    _ ≤ (16*Real.exp 4)^2*(∑_j : Fin 4,(49152:ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => smallFieldLaw_extendField_secondMoment_le n hβ hr hrr _))
        (sq_nonneg _)
    _ = _ := by norm_num

/-- A fixed constant for the beta-scaled plaquette fluctuations. -/
def plaquetteVarianceConstant : ℝ := 824633720832*Real.exp 8

theorem plaquetteVarianceConstant_pos : 0<plaquetteVarianceConstant := by
  unfold plaquetteVarianceConstant
  positivity

/-- The actual Wilson plaquette has uniformly bounded beta-scaled variance on the chart. -/
theorem smallFieldLaw_plaquette_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (p : Plaquette 4 (doubleIndex n)) :
    _root_.ProbabilityTheory.variance (fun A => β*plaquetteAction n p A)
      (smallFieldLaw n β r)≤plaquetteVarianceConstant := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hvar := smallFieldLaw_variance_le n hβ hr hrr (plaquetteAction n p) (plaquetteGradientMajorant n p)
    ((contDiff_plaquetteAction n p).of_le (by simp)) (contDiff_plaquetteGradientMajorant n p)
    (fun A hA => plaquetteAction_gradient_le n p (hA.trans (by have h := hrr.trans fluctuationRadius_le_one;linarith)))
  rw [_root_.ProbabilityTheory.variance_const_mul]
  apply (mul_le_mul_of_nonneg_left hvar (sq_nonneg β)).trans
  calc
    _ = 16384*(β*(∫ A : LogField n,plaquetteGradientMajorant n p A ∂smallFieldLaw n β r)) := by
      field_simp [hβ0.ne']
    _ ≤ 16384*((16*Real.exp 4)^2*196608) :=
      mul_le_mul_of_nonneg_left (smallFieldLaw_plaquetteGradientMajorant_le n hβ hr hrr p) (by norm_num)
    _ = plaquetteVarianceConstant := by
      unfold plaquetteVarianceConstant
      rw [show (8:ℝ)=4+4 by norm_num,Real.exp_add]
      ring


lemma plaquetteAction_eq_wilson (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (A : LogField n) :
    plaquetteAction n p A=SU2WilsonBlockIntegration.potential
      (holonomy (fun i => sectionConfig n 1 A (linkAt p i))) := by
  rw [plaquetteAction,logarithmicPlaquette_eq]
  refine congrArg SU2WilsonBlockIntegration.potential (congrArg StrongCouplingCrossing.holonomy ?_)
  funext i
  rw [plaquetteField_apply,sectionConfig_identity]

/-- The direction-zero link based at the all-odd corner is an independent integrated link. -/
def oddCornerCoTreeLink (n : ℕ) : CoTreeLink n := by
  have hval : (1 : ZMod (doubleIndex n+3)).val=1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by unfold doubleIndex;omega)]
  refine ⟨⟨((fun _ => 1),0),?_⟩,?_⟩
  · intro h
    have he := (mem_range_blockPair_iff_transverse_even _).mp h 1 (by norm_num)
    simp only [hval] at he
    norm_num at he
  · intro h
    have he := congrArg Fin.val h.1
    change (1 : ZMod (doubleIndex n+3)).val % 2=0 at he
    rw [hval] at he
    norm_num at he

theorem smallFieldLaw_variance_pos_of_ne (n : ℕ) (β : ℝ)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (F : LogField n → ℝ) (hF : Continuous F) (A : LogField n)
    (hA : ‖A‖<r) (hne : F A≠F 0) :
    0<_root_.ProbabilityTheory.variance F (smallFieldLaw n β r) := by
  have := smallFieldLaw_probability n β hr hrπ
  by_contra hnot
  have hv : _root_.ProbabilityTheory.variance F (smallFieldLaw n β r)=0 :=
    le_antisymm (not_lt.mp hnot) (_root_.ProbabilityTheory.variance_nonneg _ _)
  have he := _root_.ProbabilityTheory.ae_eq_integral_of_variance_eq_zero
    (smallFieldLaw_memLp n β hr hrπ F hF 2) hv
  have hac : volume.restrict (Metric.ball (0 : LogField n) r)≪smallFieldLaw n β r := by
    rw [smallFieldLaw_eq_tilted n β hr hrπ]
    exact absolutelyContinuous_tilted (exp_neg_hamiltonian_integrableOn n β hrπ)
  have hpoint := Measure.eqOn_open_of_ae_eq (hac.ae_eq he) Metric.isOpen_ball
    hF.continuousOn continuous_const.continuousOn
  exact hne ((hpoint (by simpa only [Metric.mem_ball,dist_zero_right] using hA)).trans
    (hpoint (Metric.mem_ball_self hr)).symm)

/-- Every volume has an actual plaquette meeting an integrated link and fluctuating nontrivially. -/
theorem exists_plaquette_variance_pos (n : ℕ) {β : ℝ} (hβ : 0<β)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    ∃ p : Plaquette 4 (doubleIndex n), (oddCornerCoTreeLink n).val.val∈support p ∧
      0<_root_.ProbabilityTheory.variance (fun A => β*plaquetteAction n p A) (smallFieldLaw n β r) := by
  let l := oddCornerCoTreeLink n
  let v : Vector := PiLp.single 2 0 (r/2)
  let A : LogField n := Pi.single l v
  have hv : ‖v‖=r/2 := by
    simp only [v,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
  have hnorm : ‖A‖=r/2 := by change ‖(Pi.single l v : LogField n)‖=r/2; rw [Pi.norm_single,hv]
  have hA : ‖A‖<r := by rw [hnorm];linarith
  have hsum : 0<∑k : CoTreeLink n,‖A k‖^2 := by
    have hs : ‖A l‖^2≤∑k : CoTreeLink n,‖A k‖^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖A k‖) (Finset.mem_univ l)
    have hl : ‖A l‖=r/2 := by simp only [A,Pi.single_eq_same,hv]
    rw [hl] at hs
    exact (sq_pos_of_pos (half_pos hr)).trans_le hs
  have ha : 0<action n 1 A :=
    (div_pos hsum (by norm_num : (0:ℝ)<32768)).trans_le
      (action_ge_coordinate_square n (fun k => ((norm_le_pi_norm A k).trans_lt hA).trans_le hrπ))
  rw [action_identity_eq_sum] at ha
  obtain ⟨p,_,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun p _ => logarithmicPlaquette_nonneg _)).mp ha
  have hpA : 0<plaquetteAction n p A := hp
  have hlp : l.val.val∈support p := by
    by_contra hh
    have hz := plaquetteField_single_zero n p l v hh
    change plaquetteField n p A=0 at hz
    simp only [plaquetteAction,hz,logarithmicPlaquette_zero,lt_self_iff_false] at hpA
  refine ⟨p,hlp,smallFieldLaw_variance_pos_of_ne n β hr hrπ _ ?_ A hA ?_⟩
  · exact continuous_const.mul (contDiff_plaquetteAction n p).continuous
  · have hz : plaquetteAction n p 0=0 := by simp [plaquetteAction]
    rw [hz,mul_zero]
    exact (mul_pos hβ hpA).ne'

/-! ### Conditional means and frozen exterior fields -/

theorem frozenSmallFieldLaw_ae_ball (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n) :
    ∀ᵐ A ∂frozenSmallFieldLaw n β r s b,‖A‖<r := by
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with A hA
  simpa only [Metric.mem_ball,dist_zero_right] using hA

theorem frozenSmallFieldLaw_memLp {V : Type*} [NormedAddCommGroup V]
    (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r)
    (F : (s → Vector) → V) (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp F p (frozenSmallFieldLaw n β r s b) := by
  have := frozenSmallFieldLaw_probability n β hr hrr s b hb
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : s → Vector) r).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [frozenSmallFieldLaw_ae_ball n β r s b] with A hA
  exact hC A (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA.le)

/-- A frozen exterior can shift the mean; its squared norm is retained explicitly. -/
theorem frozenSmallFieldLaw_link_secondMoment_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r) (l : s) :
    β*(∫ A : s → Vector,‖A l‖^2 ∂frozenSmallFieldLaw n β r s b)≤
      49152+β*‖∫ A : s → Vector,A l ∂frozenSmallFieldLaw n β r s b‖^2 := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have := frozenSmallFieldLaw_probability n β hr hrr s b hb
  have hi : Integrable (fun A : s → Vector => A l) (frozenSmallFieldLaw n β r s b) :=
    (frozenSmallFieldLaw_memLp n β hr hrr s b hb _ (by fun_prop) 1).integrable le_rfl
  have hi2 (j : Fin 3) : MemLp (fun A : s → Vector => A l j) 2 (frozenSmallFieldLaw n β r s b) :=
    frozenSmallFieldLaw_memLp n β hr hrr s b hb _ (blockCoordinate l j).continuous 2
  have h := Mettapedia.ProbabilityTheory.ConditionalMoments.scaled_integral_norm_sq_le_of_coordinate_variance
    (fun A : s → Vector => A l) hi hi2 β 16384 (fun j => by
      have hh := frozenSmallFieldLaw_coordinate_variance_le n hβ hr hrr s b hb l j
      simpa only [mul_comm] using (le_div_iff₀ hβ0).mp hh)
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at h
  exact h


/-- The conditional mean on integrated links, with the specified exterior retained. -/
def frozenMeanField (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n) : LogField n :=
  freezeCoordinates s b (fun l => ∫ A : s → Vector,A l ∂frozenSmallFieldLaw n β r s b)

theorem frozenSmallFieldLaw_freeze_secondMoment_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r) (l : CoTreeLink n) :
    β*(∫ A : s → Vector,‖freezeCoordinates s b A l‖^2 ∂frozenSmallFieldLaw n β r s b)≤
      49152+β*‖frozenMeanField n β r s b l‖^2 := by
  have := frozenSmallFieldLaw_probability n β hr hrr s b hb
  by_cases hl : l∈s
  · simpa only [freezeCoordinates_apply,dite_eq_left hl,frozenMeanField] using
      frozenSmallFieldLaw_link_secondMoment_le n hβ hr hrr s b hb ⟨l,hl⟩
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_right hl,integral_const,probReal_univ,
      one_smul]
    linarith

theorem frozenSmallFieldLaw_extendField_secondMoment_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r)
    (l : StrongCouplingCrossing.Link 4 (doubleIndex n)) :
    β*(∫ A : s → Vector,‖extendField n (freezeCoordinates s b A) l‖^2 ∂frozenSmallFieldLaw n β r s b)≤
      49152+β*‖extendField n (frozenMeanField n β r s b) l‖^2 := by
  obtain ⟨t,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases t with (j|j)|j
  · simp only [blockIndexEquiv_first,extendField_first,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero,add_zero]
    norm_num
  · simp only [blockIndexEquiv_second,extendField_second,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero,add_zero]
    norm_num
  · rw [blockIndexEquiv_unused]
    by_cases hj : WilsonBlockGauge.IsTree j.val
    · simp only [extendField_unused,dite_eq_left hj,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero,add_zero]
      norm_num
    · simpa only [extendField_unused,dite_eq_right hj] using
        frozenSmallFieldLaw_freeze_secondMoment_le n hβ hr hrr s b hb ⟨j,hj⟩

lemma norm_frozenPlaquetteAction_fderiv_le (n : ℕ) (p : StrongCouplingCrossing.Plaquette 4 (doubleIndex n))
    (s : Finset (CoTreeLink n)) (b : LogField n) (A : s → Vector)
    (hA : ‖freezeCoordinates s b A‖≤1) :
    ‖fderiv ℝ (fun A => plaquetteAction n p (freezeCoordinates s b A)) A‖≤
      16*Real.exp 4*‖plaquetteField n p (freezeCoordinates s b A)‖ := by
  have ha : HasFDerivAt (freezeCoordinates s b) (insertCoordinates s) A := by
    change HasFDerivAt (fun x => insertCoordinates s x+(fun i => if i∈s then 0 else b i))
      (insertCoordinates s) A
    exact (insertCoordinates (V := Vector) s).hasFDerivAt.add_const _
  have hd := ((contDiff_plaquetteAction n p).differentiable (by simp)).differentiableAt.hasFDerivAt.comp A ha
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact ((fderiv ℝ (plaquetteAction n p) (freezeCoordinates s b A)).le_opNorm _).trans
    (mul_le_mul (norm_plaquetteAction_fderiv_le n p hA) (norm_insertCoordinates_le s w)
      (norm_nonneg _) (by positivity))

lemma frozenPlaquetteAction_gradient_le (n : ℕ) (p : StrongCouplingCrossing.Plaquette 4 (doubleIndex n))
    (s : Finset (CoTreeLink n)) (b : LogField n) (A : s → Vector)
    (hA : ‖freezeCoordinates s b A‖≤1) :
    (∑i : s × Fin 3,
      (fderiv ℝ (fun A => plaquetteAction n p (freezeCoordinates s b A)) A
        (blockCoordinates (Pi.single i 1)))^2)≤plaquetteGradientMajorant n p (freezeCoordinates s b A) := by
  have hs := sum_blockBasis_sq_le_opNorm_sq
    (fderiv ℝ (fun A => plaquetteAction n p (freezeCoordinates s b A)) A)
  refine le_trans (b := ‖fderiv ℝ (fun A => plaquetteAction n p (freezeCoordinates s b A)) A‖^2) ?_ ?_
  · convert! hs using 1
  calc
    _ ≤ (16*Real.exp 4*‖plaquetteField n p (freezeCoordinates s b A)‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_frozenPlaquetteAction_fderiv_le n p s b A hA)
    _ = (16*Real.exp 4)^2*‖plaquetteField n p (freezeCoordinates s b A)‖^2 := mul_pow _ _ 2
    _ ≤ _ := mul_le_mul_of_nonneg_left (pi_norm_sq_le_sum_sq _) (sq_nonneg _)

theorem frozenSmallFieldLaw_plaquetteGradientMajorant_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r)
    (p : StrongCouplingCrossing.Plaquette 4 (doubleIndex n)) :
    β*(∫ A : s → Vector,plaquetteGradientMajorant n p (freezeCoordinates s b A) ∂frozenSmallFieldLaw n β r s b)≤
      (16*Real.exp 4)^2*196608+β*plaquetteGradientMajorant n p (frozenMeanField n β r s b) := by
  have := frozenSmallFieldLaw_probability n β hr hrr s b hb
  have hi (j : Fin 4) : Integrable
      (fun A : s → Vector => ‖plaquetteField n p (freezeCoordinates s b A) j‖^2) (frozenSmallFieldLaw n β r s b) :=
    (frozenSmallFieldLaw_memLp n β hr hrr s b hb _ (by
      exact (continuous_norm.comp ((continuous_apply j).comp
        ((plaquetteField n p).continuous.comp (contDiff_freezeCoordinates s b (k := 2)).continuous))).pow 2) 1).integrable le_rfl
  simp_rw [plaquetteGradientMajorant]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ = (16*Real.exp 4)^2*(∑j : Fin 4,β*(∫ A : s → Vector,‖plaquetteField n p (freezeCoordinates s b A) j‖^2 ∂frozenSmallFieldLaw n β r s b)) := by
      rw [←Finset.mul_sum];ring
    _ ≤ (16*Real.exp 4)^2*(∑j : Fin 4,(49152+β*‖plaquetteField n p (frozenMeanField n β r s b) j‖^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => frozenSmallFieldLaw_extendField_secondMoment_le n hβ hr hrr s b hb _))
        (sq_nonneg _)
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum];norm_num;ring

/-- The conditional plaquette estimate retains the shifted mean and frozen background. -/
theorem frozenSmallFieldLaw_plaquette_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤r)
    (p : StrongCouplingCrossing.Plaquette 4 (doubleIndex n)) :
    _root_.ProbabilityTheory.variance (fun A => β*plaquetteAction n p (freezeCoordinates s b A))
      (frozenSmallFieldLaw n β r s b)≤plaquetteVarianceConstant+
        16384*β*plaquetteGradientMajorant n p (frozenMeanField n β r s b) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hf := contDiff_freezeCoordinates s b (k := 2)
  have hvar := frozenSmallFieldLaw_variance_le n hβ hr hrr s b hb
    (fun A => plaquetteAction n p (freezeCoordinates s b A))
    (fun A => plaquetteGradientMajorant n p (freezeCoordinates s b A))
    (((contDiff_plaquetteAction n p).of_le (by simp)).comp hf) ((contDiff_plaquetteGradientMajorant n p).comp hf)
    (by
      intro A hA
      convert! frozenPlaquetteAction_gradient_le n p s b A
        ((norm_freezeCoordinates_le s b A (by positivity : 0≤2*r) hA
          (fun l hl => (hb l hl).trans (by linarith))).trans
          (by have hh := hrr.trans fluctuationRadius_le_one;linarith)) using 1)
  rw [_root_.ProbabilityTheory.variance_const_mul]
  apply (mul_le_mul_of_nonneg_left hvar (sq_nonneg β)).trans
  calc
    _ = 16384*(β*(∫ A : s → Vector,plaquetteGradientMajorant n p (freezeCoordinates s b A) ∂frozenSmallFieldLaw n β r s b)) := by
      field_simp [hβ0.ne']
    _ ≤ 16384*((16*Real.exp 4)^2*196608+β*plaquetteGradientMajorant n p (frozenMeanField n β r s b)) :=
      mul_le_mul_of_nonneg_left (frozenSmallFieldLaw_plaquetteGradientMajorant_le n hβ hr hrr s b hb p) (by norm_num)
    _ = _ := by
      unfold plaquetteVarianceConstant
      rw [show (8:ℝ)=4+4 by norm_num,Real.exp_add]
      ring

/-! ## Locality of the exact conditional law -/

lemma extendField_congr_at (n : ℕ) (A B : LogField n) (l : Link 4 (doubleIndex n))
    (h : ∀j : CoTreeLink n,j.val.val=l→A j=B j) : extendField n A l=extendField n B l := by
  obtain ⟨x,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases x with (i|i)|j
  · simp only [blockIndexEquiv_first,extendField_first]
  · simp only [blockIndexEquiv_second,extendField_second]
  · simp only [blockIndexEquiv_unused,extendField_unused]
    split_ifs with hj
    · rfl
    · exact h ⟨j,hj⟩ rfl

lemma plaquetteField_congr (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (A B : LogField n)
    (h : ∀l : CoTreeLink n,l.val.val∈support p→A l=B l) : plaquetteField n p A=plaquetteField n p B := by
  funext i
  change extendField n A (linkAt p i)=extendField n B (linkAt p i)
  apply extendField_congr_at
  intro l hl
  apply h l
  rw [hl]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma dist_coTree_le_of_common_plaquette (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (l k : CoTreeLink n) (hl : l.val.val∈support p) (hk : k.val.val∈support p) :
    dist l.val.val k.val.val≤1 := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hk
  simpa only [hi,hj] using WilsonMaxwellBlock.Spatial.dist_boundary_le p i j

/-- Only exterior links sharing a plaquette with an integrated link can affect
an energy increment in the conditional density. -/
lemma frozen_hamiltonian_increment_local_of_chart (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n))
    (b b' : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖<Real.pi) (hb' : ∀l∉s,‖b' l‖<Real.pi)
    (hnear : ∀l∈s,∀k : CoTreeLink n,k∉s→dist l.val.val k.val.val≤1→b k=b' k)
    (A : s → Vector) (hA : ‖A‖≤r) :
    hamiltonian n β 1 (freezeCoordinates s b A)-hamiltonian n β 1 (freezeCoordinates s b 0)=
      hamiltonian n β 1 (freezeCoordinates s b' A)-hamiltonian n β 1 (freezeCoordinates s b' 0) := by
  have hd (v : LogField n) (hv : ∀l∉s,‖v l‖<Real.pi) (X : s → Vector) (hX : ‖X‖≤r) (l : CoTreeLink n) :
      ‖freezeCoordinates s v X l‖<Real.pi := by
    by_cases hl : l∈s
    · simp only [freezeCoordinates_apply,dite_eq_left hl]
      exact ((norm_le_pi_norm X ⟨l,hl⟩).trans hX).trans_lt hrπ
    · simpa only [freezeCoordinates_apply,dite_eq_right hl] using hv l hl
  have hz : ‖(0 : s → Vector)‖≤r := by simpa using hr.le
  rw [hamiltonian_eq_sum n β 1 (hd b hb A hA),hamiltonian_eq_sum n β 1 (hd b hb 0 hz),
    hamiltonian_eq_sum n β 1 (hd b' hb' A hA),hamiltonian_eq_sum n β 1 (hd b' hb' 0 hz)]
  have hact : action n 1 (freezeCoordinates s b A)-action n 1 (freezeCoordinates s b 0)=
      action n 1 (freezeCoordinates s b' A)-action n 1 (freezeCoordinates s b' 0) := by
    simp only [action_identity_eq_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : ∃l∈s,l.val.val∈support p
    · obtain ⟨l,hl,hlp⟩ := hp
      have he (X : s → Vector) : plaquetteField n p (freezeCoordinates s b X)=
          plaquetteField n p (freezeCoordinates s b' X) := by
        apply plaquetteField_congr
        intro k hkp
        by_cases hk : k∈s
        · simp only [freezeCoordinates_apply,dite_eq_left hk]
        · simp only [freezeCoordinates_apply,dite_eq_right hk]
          exact hnear l hl k hk (dist_coTree_le_of_common_plaquette n p l k hlp hkp)
      rw [he A,he 0]
    · have he (v : LogField n) : plaquetteField n p (freezeCoordinates s v A)=
          plaquetteField n p (freezeCoordinates s v 0) := by
        apply plaquetteField_congr
        intro l hlp
        have hl : l∉s := fun hl => hp ⟨l,hl,hlp⟩
        simp only [freezeCoordinates_apply,dite_eq_right hl]
      rw [he b,he b',sub_self,sub_self]
  have hhaar : (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b A l))-
      (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b 0 l))=
      (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b' A l))-
      (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b' 0 l)) := by
    rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l∈s
    · simp only [freezeCoordinates_apply,dite_eq_left hl]
    · simp only [freezeCoordinates_apply,dite_eq_right hl,sub_self]
  have hactβ := congrArg (fun x : ℝ => β*x) hact
  simp only [mul_sub] at hactβ
  linarith

/-- The actual normalized conditional law depends only on the distance-one exterior.
This is exact locality, valid at every coupling, before any spectral-gap estimate. -/
theorem frozenSmallFieldLaw_local_of_chart (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n))
    (b b' : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖<Real.pi) (hb' : ∀l∉s,‖b' l‖<Real.pi)
    (hnear : ∀l∈s,∀k : CoTreeLink n,k∉s→dist l.val.val k.val.val≤1→b k=b' k) :
    frozenSmallFieldLaw n β r s b=frozenSmallFieldLaw n β r s b' := by
  apply tilted_neg_eq_of_sub_eq _ _ _ (0 : s → Vector)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with A hA
  exact frozen_hamiltonian_increment_local_of_chart n β s b b' hr hrπ hb hb' hnear A
    (show ‖A‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hA).le

/-- Relative local normalizers depend only on the interaction collar. -/
theorem frozenRelativeLogPartition_local (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n))
    (b b' : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖<Real.pi) (hb' : ∀l∉s,‖b' l‖<Real.pi)
    (hnear : ∀l∈s,∀k : CoTreeLink n,k∉s→dist l.val.val k.val.val≤1→b k=b' k) :
    frozenRelativeLogPartition n β r s b=frozenRelativeLogPartition n β r s b' := by
  unfold frozenRelativeLogPartition
  refine congrArg (fun z : ℝ => -Real.log z) ?_
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro A hA
  dsimp only
  rw [frozen_hamiltonian_increment_local_of_chart n β s b b' hr hrπ hb hb' hnear A
    (show ‖A‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hA).le]

/-- The small-exterior specialization of exact conditional locality. -/
lemma frozen_hamiltonian_increment_local (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n))
    (b b' : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖≤r) (hb' : ∀l∉s,‖b' l‖≤r)
    (hnear : ∀l∈s,∀k : CoTreeLink n,k∉s→dist l.val.val k.val.val≤1→b k=b' k)
    (A : s → Vector) (hA : ‖A‖≤r) :
    hamiltonian n β 1 (freezeCoordinates s b A)-hamiltonian n β 1 (freezeCoordinates s b 0)=
      hamiltonian n β 1 (freezeCoordinates s b' A)-hamiltonian n β 1 (freezeCoordinates s b' 0) :=
  frozen_hamiltonian_increment_local_of_chart n β s b b' hr hrπ
    (fun l hl => (hb l hl).trans_lt hrπ) (fun l hl => (hb' l hl).trans_lt hrπ) hnear A hA

/-- The small-exterior specialization of exact normalized-law locality. -/
theorem frozenSmallFieldLaw_local (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n))
    (b b' : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖≤r) (hb' : ∀l∉s,‖b' l‖≤r)
    (hnear : ∀l∈s,∀k : CoTreeLink n,k∉s→dist l.val.val k.val.val≤1→b k=b' k) :
    frozenSmallFieldLaw n β r s b=frozenSmallFieldLaw n β r s b' :=
  frozenSmallFieldLaw_local_of_chart n β s b b' hr hrπ
    (fun l hl => (hb l hl).trans_lt hrπ) (fun l hl => (hb' l hl).trans_lt hrπ) hnear

/-- The exterior links which can share an action term with the region. -/
def interactionCollar (n : ℕ) (s : Finset (CoTreeLink n)) : Finset (CoTreeLink n) :=
  sᶜ.filter (fun k => ∃l∈s,dist l.val.val k.val.val≤1)

lemma mem_interactionCollar (n : ℕ) (s : Finset (CoTreeLink n)) (k : CoTreeLink n) :
    k∈interactionCollar n s ↔ k∉s ∧ ∃l∈s,dist l.val.val k.val.val≤1 := by
  simp only [interactionCollar,Finset.mem_filter,Finset.mem_compl]

/-- A representative exterior retaining precisely the interaction collar. -/
def collarExterior (n : ℕ) (s : Finset (CoTreeLink n)) (b : LogField n) : LogField n :=
  fun k => if k∈interactionCollar n s then b k else 0

/-- Linear projection onto the interaction collar. -/
def collarProjection (n : ℕ) (s : Finset (CoTreeLink n)) : LogField n →L[ℝ] LogField n :=
  ContinuousLinearMap.pi (fun k => if k∈interactionCollar n s then ContinuousLinearMap.proj k else 0)
lemma collarProjection_apply (n : ℕ) (s : Finset (CoTreeLink n)) (b : LogField n) :
    collarProjection n s b=collarExterior n s b := by
  funext k
  by_cases hk : k∈interactionCollar n s <;> simp [collarProjection,collarExterior,hk]
lemma collarProjection_single (n : ℕ) (s : Finset (CoTreeLink n)) (j : CoTreeLink n) (v : Vector) :
    collarProjection n s (Pi.single j v)=if j∈interactionCollar n s then Pi.single j v else 0 := by
  rw [collarProjection_apply]
  funext k
  by_cases hkj : k=j
  · subst k
    by_cases hj : j∈interactionCollar n s <;> simp [collarExterior,hj]
  · simp only [collarExterior,Pi.single_eq_of_ne hkj]
    split_ifs <;> simp [Pi.single_eq_of_ne hkj]

lemma exterior_chart_eventually (n : ℕ) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀k∉s,‖b k‖<Real.pi) :
    ∀ᶠy in 𝓝 b,∀k∉s,‖y k‖<Real.pi := by
  apply Filter.eventually_all.mpr
  intro k
  by_cases hk : k∈s
  · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hk))
  · have hc : Continuous (fun y : LogField n => ‖y k‖) := by fun_prop
    filter_upwards [(hc.continuousAt.eventually_lt_const (hb k hk))] with y hy
    intro _
    exact hy

lemma collarExterior_norm_le (n : ℕ) (s : Finset (CoTreeLink n)) (b : LogField n)
    {R : ℝ} (hR : 0≤R) (hb : ∀k∈interactionCollar n s,‖b k‖≤R) (k : CoTreeLink n) :
    ‖collarExterior n s b k‖≤R := by
  unfold collarExterior
  split_ifs with hk
  · exact hb k hk
  · simpa only [norm_zero] using hR

/-- Distant large coordinates cancel between the density and its normalizer.
Only the collar must be small for subsequent small-field estimates. -/
theorem frozenSmallFieldLaw_eq_collar (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀k∉s,‖b k‖<Real.pi) :
    frozenSmallFieldLaw n β r s b=frozenSmallFieldLaw n β r s (collarExterior n s b) := by
  apply frozenSmallFieldLaw_local_of_chart n β s b _ hr hrπ hb
  · intro k hk
    unfold collarExterior
    split_ifs
    · exact hb k hk
    · simpa only [norm_zero] using Real.pi_pos
  · intro l hl k hk hdist
    simp only [collarExterior,if_pos ((mem_interactionCollar n s k).mpr ⟨hk,l,hl,hdist⟩)]

theorem frozenRelativeLogPartition_eq_collar (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖<Real.pi) :
    frozenRelativeLogPartition n β r s b=frozenRelativeLogPartition n β r s (collarExterior n s b) := by
  apply frozenRelativeLogPartition_local n β s b (collarExterior n s b) hr hrπ hb
  · intro k hk
    unfold collarExterior
    split_ifs
    · exact hb k hk
    · simpa only [norm_zero] using Real.pi_pos
  · intro l hl k hk hdist
    simp only [collarExterior,ite_eq_left ((mem_interactionCollar n s k).mpr ⟨hk,l,hl,hdist⟩)]

/-- The frozen-exterior theorem applies when the protective collar is small,
regardless of the size of distant coordinates inside the logarithmic domain. -/
theorem frozenSmallFieldLaw_approximate_tensorization_of_collar (n : ℕ) {β : ℝ}
    (hβ : couplingThreshold≤β) {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀k∉s,‖b k‖<Real.pi) (hcol : ∀k∈interactionCollar n s,‖b k‖≤2*r)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenSmallFieldLaw n β r s b)) :
    _root_.ProbabilityTheory.variance F (frozenSmallFieldLaw n β r s b)≤tensorizationConstant*
      (∑c : Fin 4 × ZMod 2,_root_.ProbabilityTheory.variance
        (F-MeasureTheory.condExp (frozenColourOutside n s c) (frozenSmallFieldLaw n β r s b) F)
        (frozenSmallFieldLaw n β r s b)) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  rw [frozenSmallFieldLaw_eq_collar n β s b hr hrπ hb] at hF ⊢
  exact frozenSmallFieldLaw_approximate_tensorization n hβ hr hrr s (collarExterior n s b)
    (fun k _ => collarExterior_norm_le n s b (by positivity) hcol k) F hF

/-! ## Independent colour classes -/

private lemma sum_single_increment_of_coordinate {ι V : Type*} [Fintype ι] [DecidableEq ι] [Zero V]
    (F : (ι → V) → ℝ) (i : ι) (hF : ∀A B,A i=B i→F A=F B) (A : ι → V) :
    F A-F 0=∑j,(F (Pi.single j (A j))-F 0) := by
  rw [Finset.sum_eq_single i]
  · rw [hF A (Pi.single i (A i)) (by simp)]
  · intro j _ hji
    rw [hF (Pi.single j (A j)) 0 (by simp [hji]),sub_self]
  · simp

lemma coTree_eq_of_colour_eq_of_mem_support (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    {l k : CoTreeLink n} (hl : l.val.val∈support p) (hk : k.val.val∈support p)
    (h : linkColour l.val.val=linkColour k.val.val) : l=k := by
  exact Subtype.ext (Subtype.ext (link_eq_of_colour_eq_of_mem_support p hl hk h))

/-- At one colour, every plaquette has at most one variable left to integrate.
The exact ordered Wilson plaquette therefore has no mixed colour increment. -/
theorem plaquetteAction_colour_increment (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (s : Finset (CoTreeLink n)) (b : LogField n) (c : Fin 4 × ZMod 2)
    (hcolour : ∀l∈s,linkColour l.val.val=c) (A : s → Vector) :
    plaquetteAction n p (freezeCoordinates s b A)-plaquetteAction n p (freezeCoordinates s b 0)=
      ∑j : s,(plaquetteAction n p (freezeCoordinates s b (Pi.single j (A j)))-
        plaquetteAction n p (freezeCoordinates s b 0)) := by
  let F : (s → Vector) → ℝ := fun A => plaquetteAction n p (freezeCoordinates s b A)
  have hlocal (X Y : s → Vector)
      (he : ∀l : s,l.val.val.val∈support p→X l=Y l) : F X=F Y := by
    apply congrArg logarithmicPlaquette
    apply plaquetteField_congr
    intro l hl
    by_cases hs : l∈s
    · simpa only [freezeCoordinates_apply,dite_eq_left hs] using he ⟨l,hs⟩ hl
    · simp only [freezeCoordinates_apply,dite_eq_right hs]
  by_cases hp : ∃l : s,l.val.val.val∈support p
  · obtain ⟨i,hi⟩ := hp
    apply sum_single_increment_of_coordinate F i
    intro X Y hXY
    apply hlocal X Y
    intro l hl
    have he : l=i := Subtype.ext (coTree_eq_of_colour_eq_of_mem_support n p hl hi
      ((hcolour l.val l.property).trans (hcolour i.val i.property).symm))
    simpa only [he] using hXY
  · have he (X : s → Vector) : F X=F 0 := hlocal X 0 (fun l hl => (hp ⟨l,hl⟩).elim)
    change F A-F 0=∑j,(F (Pi.single j (A j))-F 0)
    simp only [he,sub_self,Finset.sum_const_zero]

lemma haarPotential_coordinate_increment (n : ℕ) (s : Finset (CoTreeLink n)) (b : LogField n)
    (l : CoTreeLink n) (A : s → Vector) :
    haarPotential (freezeCoordinates s b A l)-haarPotential (freezeCoordinates s b 0 l)=
      ∑j : s,(haarPotential (freezeCoordinates s b (Pi.single j (A j)) l)-
        haarPotential (freezeCoordinates s b 0 l)) := by
  by_cases hl : l∈s
  · apply sum_single_increment_of_coordinate (fun X : s → Vector =>
      haarPotential (freezeCoordinates s b X l)) (⟨l,hl⟩ : s)
    intro X Y hXY
    simp only [freezeCoordinates_apply,dite_eq_left hl,hXY]
  · simp only [freezeCoordinates_apply,dite_eq_right hl,sub_self,Finset.sum_const_zero]

/-- Exact additivity of the full conditional Hamiltonian on a colour class.
The Haar potential is included; no quadratic approximation is used. -/
theorem hamiltonian_colour_increment (n : ℕ) (β : ℝ)
    (s : Finset (CoTreeLink n)) (b : LogField n) (c : Fin 4 × ZMod 2)
    (hcolour : ∀l∈s,linkColour l.val.val=c) {r : ℝ} (hr : 0≤r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖≤r) (A : s → Vector) (hA : ‖A‖≤r) :
    hamiltonian n β 1 (freezeCoordinates s b A)-hamiltonian n β 1 (freezeCoordinates s b 0)=
      ∑j : s,(hamiltonian n β 1 (freezeCoordinates s b (Pi.single j (A j)))-
        hamiltonian n β 1 (freezeCoordinates s b 0)) := by
  have hzero : ‖(0 : s → Vector)‖≤r := by simpa using hr
  have hs (j : s) : ‖(Pi.single j (A j) : s → Vector)‖≤r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    by_cases hi : i=j
    · subst i
      simpa using (norm_le_pi_norm A j).trans hA
    · simp [hi,hr]
  have hchart (X : s → Vector) (hX : ‖X‖≤r) (l : CoTreeLink n) :
      ‖freezeCoordinates s b X l‖<Real.pi :=
    ((norm_le_pi_norm _ l).trans (norm_freezeCoordinates_le s b X hr hX hb)).trans_lt hrπ
  let DP (X : s → Vector) (p : Plaquette 4 (doubleIndex n)) :=
    plaquetteAction n p (freezeCoordinates s b X)-plaquetteAction n p (freezeCoordinates s b 0)
  let DJ (X : s → Vector) (l : CoTreeLink n) :=
    haarPotential (freezeCoordinates s b X l)-haarPotential (freezeCoordinates s b 0 l)
  have hinc (X : s → Vector) (hX : ‖X‖≤r) :
      hamiltonian n β 1 (freezeCoordinates s b X)-hamiltonian n β 1 (freezeCoordinates s b 0)=
        β*(∑p,DP X p)+∑l,DJ X l := by
    rw [hamiltonian_eq_sum n β 1 (hchart X hX),hamiltonian_eq_sum n β 1 (hchart 0 hzero)]
    simp only [action_identity_eq_sum,DP,DJ,plaquetteAction,Finset.sum_sub_distrib]
    ring
  have hp (p : Plaquette 4 (doubleIndex n)) : DP A p=∑j : s,DP (Pi.single j (A j)) p :=
    plaquetteAction_colour_increment n p s b c hcolour A
  have hj (l : CoTreeLink n) : DJ A l=∑j : s,DJ (Pi.single j (A j)) l :=
    haarPotential_coordinate_increment n s b l A
  rw [hinc A hA]
  simp_rw [hinc _ (hs _)]
  simp_rw [hp,hj]
  rw [Finset.sum_comm (f := fun p j => DP (Pi.single j (A j)) p),
    Finset.sum_comm (f := fun l j => DJ (Pi.single j (A j)) l)]
  rw [Finset.mul_sum,Finset.sum_add_distrib]

/-- The actual conditional Wilson law on any one colour class factors into
its one-link conditional laws. The one-link potentials include the Haar term. -/
theorem frozenSmallFieldLaw_eq_pi_of_colour (n : ℕ) (β : ℝ)
    (s : Finset (CoTreeLink n)) (b : LogField n) (c : Fin 4 × ZMod 2)
    (hcolour : ∀l∈s,linkColour l.val.val=c) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖≤r) :
    frozenSmallFieldLaw n β r s b=Measure.pi (fun j : s =>
      (volume.restrict (Metric.ball (0 : Vector) r)).tilted (fun v =>
        -(hamiltonian n β 1 (freezeCoordinates s b (Pi.single j v))-
          hamiltonian n β 1 (freezeCoordinates s b 0)))) := by
  let H : (s → Vector) → ℝ := fun A => hamiltonian n β 1 (freezeCoordinates s b A)
  let μ : Measure (s → Vector) := volume.restrict (Metric.ball 0 r)
  have hV : μ=Measure.pi (fun _ : s => volume.restrict (Metric.ball (0 : Vector) r)) :=
    volume_restrict_pi_ball hr
  change μ.tilted (fun A => -H A)=_
  rw [←Mettapedia.ProbabilityTheory.ConditionalMoments.tilted_sum_pi]
  rw [←hV]
  rw [←tilted_add_const μ (fun A => -H A) (H 0)]
  apply tilted_congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
  have h := hamiltonian_colour_increment n β s b c hcolour hr.le hrπ hb A
    (show ‖A‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hA).le
  change H A-H 0=∑j : s,(H (Pi.single j (A j))-H 0) at h
  change -H A+H 0=∑j : s,-(H (Pi.single j (A j))-H 0)
  rw [Finset.sum_neg_distrib,←h]
  ring

/-! ## Exact weighted integration on conditional charts -/

section ConditionalCharts
open WilsonBlockElimination

abbrev ChartInterior {n : ℕ} (s : Finset (CoTreeLink n)) (r : ℝ) :=
  Metric.closedBall (0 : s → Vector) r

abbrev ChartExterior {n : ℕ} (s : Finset (CoTreeLink n)) (r : ℝ) :=
  Metric.closedBall (0 : {l : CoTreeLink n // l∉s} → Vector) r

/-- Exterior coordinates, extended by zero on the integrated links. -/
def chartExteriorField {n : ℕ} (s : Finset (CoTreeLink n)) {r : ℝ}
    (b : ChartExterior s r) : LogField n :=
  fun l => if h : l∈s then 0 else b.val ⟨l,h⟩

lemma chartExteriorField_norm_le {n : ℕ} (s : Finset (CoTreeLink n)) {r : ℝ}
    (b : ChartExterior s r) (l : CoTreeLink n) (hl : l∉s) :
    ‖chartExteriorField s b l‖≤r := by
  simp only [chartExteriorField,dite_eq_right hl]
  exact (norm_le_pi_norm b.val ⟨l,hl⟩).trans
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using b.property)

lemma closedBallSplitJoin_eq_freeze {n : ℕ} (s : Finset (CoTreeLink n)) {r : ℝ}
    (b : ChartExterior s r) (A : ChartInterior s r) :
    closedBallSplitJoin s r (b,A)=freezeCoordinates s (chartExteriorField s b) A.val := by
  ext l j
  by_cases hl : l∈s <;> simp [closedBallSplitJoin_apply,freezeCoordinates,insertCoordinates,chartExteriorField,hl]

/-- The actual Haar Hamiltonian weight in exterior/interior coordinates. -/
def chartWeight (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) : C(ChartExterior s r × ChartInterior s r,ℝ) :=
  ⟨fun p => Real.exp (-hamiltonian n β 1 (closedBallSplitJoin s r p)),by
    apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (contDiffAt_hamiltonian_identity n β (fun l =>
      ((norm_le_pi_norm _ l).trans (norm_closedBallSplitJoin_le s hr.le p)).trans_lt hrπ)).continuousAt.comp
    exact (continuous_closedBallSplitJoin s r).continuousAt⟩

lemma chartWeight_pos (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (p : ChartExterior s r × ChartInterior s r) :
    0<chartWeight n β s hr hrπ p := Real.exp_pos _

/-- The same observable, pulled back through the exact split of chart coordinates. -/
def chartObservable {n : ℕ} (s : Finset (CoTreeLink n)) (r : ℝ)
    (F : LogField n → ℝ) (hF : Continuous F) : C(ChartExterior s r × ChartInterior s r,ℝ) :=
  ⟨fun p => F (closedBallSplitJoin s r p),hF.comp (continuous_closedBallSplitJoin s r)⟩

lemma chartObservable_mul {n : ℕ} (s : Finset (CoTreeLink n)) (r : ℝ)
    (F G : LogField n → ℝ) (hF : Continuous F) (hG : Continuous G) :
    chartObservable s r (fun A => F A*G A) (hF.mul hG)=
      chartObservable s r F hF*chartObservable s r G hG := rfl

/-- The compact weighted state is exactly the original ball-conditioned Wilson law. -/
theorem chart_expectation (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (F : LogField n → ℝ) (hF : Continuous F) :
    expectation ((closedBallProbability (E := {l : CoTreeLink n // l∉s} → Vector) r).prod
      (closedBallProbability (E := s → Vector) r)) (chartWeight n β s hr hrπ)
      (chartObservable s r F hF)=∫A,F A ∂smallFieldLaw n β r := by
  rw [smallFieldLaw_eq_tilted n β hr hrπ.le]
  rw [←volume_restrict_closedBall_eq_ball 0 hr.ne']
  have h := (measurePreserving_closedBallSplitJoin_tilted s hr (hamiltonian n β 1)).integral_comp
    (measurableEmbedding_closedBallSplitJoin s r) F
  rw [integral_tilted_neg] at h
  rw [←h]
  unfold expectation chartWeight chartObservable
  simp only [ContinuousMap.coe_mk,mul_comm]

/-- The existing normalized projection integrates against the specified frozen Wilson law. -/
theorem chart_project (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (F : LogField n → ℝ) (hF : Continuous F)
    (b : ChartExterior s r) :
    let ν := closedBallProbability (E := s → Vector) r
    letI := closedBallProbability_probability (E := s → Vector) hr
    project ν (chartWeight n β s hr hrπ) (chartWeight_pos n β s hr hrπ)
      (chartObservable s r F hF) b=
      ∫A : s → Vector,F (freezeCoordinates s (chartExteriorField s b) A)
        ∂frozenSmallFieldLaw n β r s (chartExteriorField s b) := by
  dsimp only
  rw [project_apply]
  unfold frozenSmallFieldLaw
  rw [←volume_restrict_closedBall_eq_ball 0 hr.ne']
  rw [←integral_closedBallProbability_tilted hr (fun A => hamiltonian n β 1 (freezeCoordinates s (chartExteriorField s b) A))
    (fun A => F (freezeCoordinates s (chartExteriorField s b) A)),integral_tilted_neg]
  unfold expectation chartWeight chartObservable
  simp only [ContinuousMap.coe_mk,ContinuousMap.curry_apply,closedBallSplitJoin_eq_freeze,mul_comm]

/-- The fiber covariance carried by the route is the covariance of the actual frozen law. -/
theorem chart_fiberCovariance (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) {r : ℝ}
    (hr : 0<r) (hrr : r≤fluctuationRadius) (F G : LogField n → ℝ)
    (hF : Continuous F) (hG : Continuous G) (b : ChartExterior s r) :
    let ν := closedBallProbability (E := s → Vector) r
    letI := closedBallProbability_probability (E := s → Vector) hr
    let hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
    fiberCovariance ν (chartWeight n β s hr hrπ) (chartWeight_pos n β s hr hrπ)
      (chartObservable s r F hF) (chartObservable s r G hG) b=
      _root_.ProbabilityTheory.covariance
        (fun A => F (freezeCoordinates s (chartExteriorField s b) A))
        (fun A => G (freezeCoordinates s (chartExteriorField s b) A))
        (frozenSmallFieldLaw n β r s (chartExteriorField s b)) := by
  dsimp only
  have := closedBallProbability_probability (E := s → Vector) hr
  have hb := chartExteriorField_norm_le s b
  have := frozenSmallFieldLaw_probability n β hr hrr s (chartExteriorField s b) hb
  have hfc : Continuous (fun A => F (freezeCoordinates s (chartExteriorField s b) A)) :=
    hF.comp (contDiff_freezeCoordinates s (chartExteriorField s b) (k := 2)).continuous
  have hgc : Continuous (fun A => G (freezeCoordinates s (chartExteriorField s b) A)) :=
    hG.comp (contDiff_freezeCoordinates s (chartExteriorField s b) (k := 2)).continuous
  rw [_root_.ProbabilityTheory.covariance_eq_sub
    (frozenSmallFieldLaw_memLp n β hr hrr s (chartExteriorField s b) hb _ hfc 2)
    (frozenSmallFieldLaw_memLp n β hr hrr s (chartExteriorField s b) hb _ hgc 2)]
  change project _ _ _ (chartObservable s r F hF*chartObservable s r G hG) b-
    project _ _ _ (chartObservable s r F hF) b*project _ _ _ (chartObservable s r G hG) b=_
  rw [←chartObservable_mul,chart_project,chart_project,chart_project]
  rfl

/-- Exact covariance transport on the actual chart law, retaining the generated exterior
weight and the conditional-mean covariance. -/
theorem smallFieldLaw_covariance_decomposition (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (F G : LogField n → ℝ) (hF : Continuous F) (hG : Continuous G) :
    let μ := closedBallProbability (E := {l : CoTreeLink n // l∉s} → Vector) r
    let ν := closedBallProbability (E := s → Vector) r
    letI := closedBallProbability_probability (E := {l : CoTreeLink n // l∉s} → Vector) hr
    letI := closedBallProbability_probability (E := s → Vector) hr
    let W := chartWeight n β s hr hrπ
    let hW := chartWeight_pos n β s hr hrπ
    let f := chartObservable s r F hF
    let g := chartObservable s r G hG
    _root_.ProbabilityTheory.covariance F G (smallFieldLaw n β r)=
      covariance μ (marginal ν W) (project ν W hW f) (project ν W hW g)+
      expectation μ (marginal ν W) (fiberCovariance ν W hW f g) := by
  dsimp only
  have := closedBallProbability_probability (E := {l : CoTreeLink n // l∉s} → Vector) hr
  have := closedBallProbability_probability (E := s → Vector) hr
  rw [←covariance_decomposition]
  have := smallFieldLaw_probability n β hr hrπ.le
  rw [_root_.ProbabilityTheory.covariance_eq_sub
    (smallFieldLaw_memLp n β hr hrπ.le F hF 2) (smallFieldLaw_memLp n β hr hrπ.le G hG 2)]
  unfold covariance
  rw [←chartObservable_mul,chart_expectation,chart_expectation,chart_expectation]
  rfl

/-- The actual weighted projection inherits the proved plaquette fluctuation bound,
with the exterior-dependent mean field retained. -/
theorem chart_plaquette_fiberVariance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (s : Finset (CoTreeLink n)) {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (p : StrongCouplingCrossing.Plaquette 4 (WilsonDyadicGeometry.doubleIndex n))
    (b : ChartExterior s r) :
    let ν := closedBallProbability (E := s → Vector) r
    letI := closedBallProbability_probability (E := s → Vector) hr
    let hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
    let f := chartObservable s r (fun A => β*plaquetteAction n p A)
      ((contDiff_plaquetteAction n p).continuous.const_mul β)
    fiberCovariance ν (chartWeight n β s hr hrπ) (chartWeight_pos n β s hr hrπ) f f b≤
      plaquetteVarianceConstant+16384*β*plaquetteGradientMajorant n p
        (frozenMeanField n β r s (chartExteriorField s b)) := by
  dsimp only
  have := closedBallProbability_probability (E := s → Vector) hr
  rw [chart_fiberCovariance n β s hr hrr]
  have hc : Continuous (fun A => β*plaquetteAction n p (freezeCoordinates s (chartExteriorField s b) A)) :=
    ((contDiff_plaquetteAction n p).continuous.const_mul β).comp
      (contDiff_freezeCoordinates s (chartExteriorField s b) (k := 2)).continuous
  rw [_root_.ProbabilityTheory.covariance_self hc.aemeasurable]
  exact frozenSmallFieldLaw_plaquette_variance_le n hβ hr hrr s (chartExteriorField s b)
    (chartExteriorField_norm_le s b) p

end ConditionalCharts

/-! ## Returning from the chart to the original law -/

lemma law_ae_ball (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    ∀ᵐ A ∂law n β c,‖A‖<Real.pi := by
  rw [law_eq_hamiltonian]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ : CoTreeLink n => measurableSet_ball))] with A hA
  apply (pi_norm_lt_iff Real.pi_pos).mpr
  intro l
  simpa only [Metric.mem_ball,dist_zero_right] using hA l (mem_univ l)

lemma law_memLp {V : Type*} [NormedAddCommGroup V]
    (n : ℕ) (β : ℝ) (c : CoarseConfig n) (F : LogField n → V) (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp F p (law n β c) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : LogField n) Real.pi).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [law_ae_ball n β c] with A hA
  exact hC A (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA.le)

/-- A beta-normalized plaquette remains nonconstant under the original,
unconditioned identity-fiber logarithmic law. -/
theorem exists_original_plaquette_variance_pos (n : ℕ) {β : ℝ} (hβ : 0<β) :
    ∃p : Plaquette 4 (doubleIndex n),(oddCornerCoTreeLink n).val.val∈support p ∧
      0<_root_.ProbabilityTheory.variance (fun A => β*plaquetteAction n p A) (law n β 1) := by
  obtain ⟨p,hp,hvar⟩ := exists_plaquette_variance_pos n hβ
    fluctuationRadius_pos ((fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi]))
  have := smallFieldLaw_probability n β fluctuationRadius_pos
    ((fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi]))
  refine ⟨p,hp,Mettapedia.ProbabilityTheory.ConditionalMoments.variance_pos_of_absolutelyContinuous
    (ν := smallFieldLaw n β fluctuationRadius) ?_
    (law_memLp n β 1 _ ((contDiff_plaquetteAction n p).continuous.const_mul β) 2) hvar⟩
  exact _root_.ProbabilityTheory.cond_absolutelyContinuous

/-- Thermal-scale logarithmic second moments under the original identity fiber. -/
theorem law_scaled_link_secondMoment_le (n : ℕ) {β : ℝ} (hβ : 0<β) (l : CoTreeLink n) :
    (∫A,β*‖A l‖^2 ∂law n β 1)≤2*thermalLinkBudget := by
  let F : C(Field n,ℝ) := ⟨fun v => β*length (sectionField n 1 v l.val.val)^2,by fun_prop⟩
  have hi := (law_memLp n β 1 (fun A : LogField n => β*‖A l‖^2) (by fun_prop) 1).integrable le_rfl
  have hF := (law_memLp n β 1 (fun A => 2*F (expField n A)) (by fun_prop) 1).integrable le_rfl
  have hb : (∫A,β*‖A l‖^2 ∂law n β 1)≤∫A,2*F (expField n A) ∂law n β 1 := by
    apply integral_mono_ae hi hF
    filter_upwards [law_ae_ball n β 1] with A hA
    have hlog := norm_logChart_sq_le_potential (expChart (A l))
    have hAl : ‖A l‖<Real.pi := by
      exact (norm_le_pi_norm A l).trans_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hA)
    rw [logChart_expChart hAl] at hlog
    have he : sectionField n 1 (expField n A) l.val.val=expChart (A l) := by
      change sectionConfig n 1 A l.val.val=_
      rw [sectionConfig_identity]
      simp only [extendField_unused,dite_eq_right l.property]
    change β*‖A l‖^2≤2*(β*length (sectionField n 1 (expField n A) l.val.val)^2)
    rw [he,length_sq_potential]
    nlinarith [mul_le_mul_of_nonneg_left hlog hβ.le]
  apply hb.trans
  rw [integral_const_mul,integral_law]
  exact mul_le_mul_of_nonneg_left (reduced_scaled_link_mean_square_le n hβ l.val.val) (by norm_num)

/-- The original identity-fiber law conditioned on the excluded chart complement. -/
def largeFieldLaw (n : ℕ) (β r : ℝ) : Measure (LogField n) :=
  _root_.ProbabilityTheory.cond (law n β 1) (Metric.ball 0 r)ᶜ

/-- The original probability weights and both conditional laws are retained. -/
theorem law_integral_chart_partition (n : ℕ) (β r : ℝ) (F : LogField n → ℝ) (hF : Continuous F) :
    (∫A,F A ∂law n β 1)=
      (law n β 1).real (Metric.ball 0 r)*(∫A,F A ∂smallFieldLaw n β r)+
      (law n β 1).real (Metric.ball 0 r)ᶜ*(∫A,F A ∂largeFieldLaw n β r) := by
  exact Mettapedia.ProbabilityTheory.ConditionalMoments.integral_cond_partition Metric.isOpen_ball.measurableSet
    ((law_memLp n β 1 F hF 1).integrable le_rfl)

/-- Returning from the chart to the original law requires both the excluded covariance
and the difference of conditional means. No comparison probability is assumed. -/
theorem law_covariance_chart_partition (n : ℕ) (β r : ℝ)
    (F G : LogField n → ℝ) (hF : Continuous F) (hG : Continuous G) :
    _root_.ProbabilityTheory.covariance F G (law n β 1)=
      (law n β 1).real (Metric.ball 0 r)*_root_.ProbabilityTheory.covariance F G (smallFieldLaw n β r)+
      (law n β 1).real (Metric.ball 0 r)ᶜ*_root_.ProbabilityTheory.covariance F G (largeFieldLaw n β r)+
      (law n β 1).real (Metric.ball 0 r)*(law n β 1).real (Metric.ball 0 r)ᶜ*
        ((∫A,F A ∂smallFieldLaw n β r)-(∫A,F A ∂largeFieldLaw n β r))*
        ((∫A,G A ∂smallFieldLaw n β r)-(∫A,G A ∂largeFieldLaw n β r)) := by
  exact Mettapedia.ProbabilityTheory.ConditionalMoments.covariance_cond_partition Metric.isOpen_ball.measurableSet
    (law_memLp n β 1 F hF 2) (law_memLp n β 1 G hG 2)

open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Shifted logarithmic means are paid under the selected original law, with
its event probability retained. The conditioning sigma-algebra is arbitrary. -/
theorem law_event_weighted_mean_budget (n : ℕ) {β : ℝ} (hβ : 0<β) (l : CoTreeLink n)
    (m : MeasurableSpace (LogField n)) (hm : m≤(MeasurableSpace.pi))
    (s : Set (LogField n)) (hs : @MeasurableSet (LogField n) (MeasurableSpace.pi) s) :
    (law n β 1).real s*(∫A,β*‖MeasureTheory.condExp m (ProbabilityTheory.cond (law n β 1) s)
      (fun B => B l) A‖^2 ∂ProbabilityTheory.cond (law n β 1) s)≤2*thermalLinkBudget := by
  let : MeasurableSpace (LogField n) := MeasurableSpace.pi
  have h := event_weighted_condExp_norm_sq_le (μ := law n β 1) (F := fun A : LogField n => A l) hs hm
    (law_memLp n β 1 (fun A : LogField n => A l) (by fun_prop) 2)
  rw [integral_const_mul]
  calc
    _ = β*((law n β 1).real s*(∫A,‖MeasureTheory.condExp m (ProbabilityTheory.cond (law n β 1) s)
      (fun B => B l) A‖^2 ∂ProbabilityTheory.cond (law n β 1) s)) := by ring
    _ ≤ β*(∫A,‖A l‖^2 ∂law n β 1) := mul_le_mul_of_nonneg_left h hβ.le
    _ = ∫A,β*‖A l‖^2 ∂law n β 1 := (integral_const_mul _ _).symm
    _ ≤ _ := law_scaled_link_secondMoment_le n hβ l

/-- Frozen logarithmic means equal the measurable logarithmic marks of the
actual Haar kernel; no global continuity of the logarithm is assumed. -/
lemma frozenMeanField_eq_logHaar_mean (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (l : CoTreeLink n) :
    frozenMeanField n β r s b l=
      ∫u,logChart (Function.updateFinset (expField n b) s u l)
        ∂normalizedLaw (Measure.pi (fun _ : s => smallHaar r)) (frozenGroupWeight n β s (expField n b)) := by
  have := frozenSmallFieldLaw_probability_of_chart n β hr hrπ s b hb
  have hm := measurePreserving_frozenSmallFieldLaw n β hr hrπ s b hb
  have hme : Measurable (fun u : s → SU2 => logChart (Function.updateFinset (expField n b) s u l)) :=
    measurable_logChart.comp ((measurable_pi_apply l).comp (continuous_updateFinset (expField n b) s).measurable)
  have hi := integral_map (μ := frozenSmallFieldLaw n β r s b) hm.measurable.aemeasurable hme.aestronglyMeasurable
  rw [hm.map_eq] at hi
  rw [hi]
  have he : (fun A : s → Vector => logChart (Function.updateFinset (expField n b) s
      (fun k => expChart (A k)) l))=ᵐ[frozenSmallFieldLaw n β r s b]
      (fun A => freezeCoordinates s b A l) := by
    filter_upwards [frozenSmallFieldLaw_ae_ball n β r s b] with A hA
    rw [←expField_freeze]
    change logChart (expChart (freezeCoordinates s b A l))=_
    apply logChart_expChart
    by_cases hl : l∈s
    · simpa only [freezeCoordinates_apply,dite_eq_left hl] using ((norm_le_pi_norm A ⟨l,hl⟩).trans_lt hA).trans_le hrπ
    · simpa only [freezeCoordinates_apply,dite_eq_right hl] using hb l hl
  rw [integral_congr_ae he]
  by_cases hl : l∈s
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_left hl]
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_right hl,integral_const,probReal_univ,one_smul]

lemma frozenMeanField_coordinate_eq_fullHaar_mean (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (l : CoTreeLink n) (i : Fin 3) :
    (frozenMeanField n β r s b l) i=
      ∫v,(logChart (pin sᶜ (expField n b) v l)) i
        ∂(Measure.pi (fun _ : CoTreeLink n => smallHaar r)).tilted
          (fun v => Real.log (reducedWeight n β 1 (pin sᶜ (expField n b) v))) := by
  have := smallHaar_probability hr hrπ
  rw [integral_tilted_pin_compl _ _ (reducedWeight_pos n β 1) s (expField n b)
    (fun v => (logChart (v l)) i) ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_logChart.comp (measurable_pi_apply l)))]
  rw [frozenMeanField_eq_logHaar_mean n β hr hrπ s b hb l]
  rw [normalizedLaw_eq_tilted_log _ _ (frozenGroupWeight_pos n β s (expField n b))]
  let μ := (Measure.pi (fun _ : s => smallHaar r)).tilted
    (fun A => Real.log (reducedWeight n β 1 (Function.updateFinset (expField n b) s A)))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted
    (integrable_continuous _ ⟨_,(frozenGroupWeight n β s (expField n b)).continuous.log
      (fun u => (frozenGroupWeight_pos n β s (expField n b) u).ne') |>.rexp⟩)
  have hfi : Integrable (fun u : s → SU2 => logChart (Function.updateFinset (expField n b) s u l)) μ := by
    apply (MemLp.of_bound (measurable_logChart.comp ((measurable_pi_apply l).comp
      (continuous_updateFinset (expField n b) s).measurable)).aestronglyMeasurable Real.pi
      (ae_of_all _ (fun u => (norm_logChart_lt_pi _).le)) : MemLp _ 1 μ).integrable le_rfl
  exact ((EuclideanSpace.proj i).integral_comp_comm hfi).symm

lemma norm_extendField_mono (n : ℕ) (A B : LogField n)
    (hAB : ∀l,‖A l‖≤‖B l‖) (l : Link 4 (doubleIndex n)) :
    ‖extendField n A l‖≤‖extendField n B l‖ := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,extendField_first,le_refl]
  · simp only [blockIndexEquiv_second,extendField_second,le_refl]
  · simp only [blockIndexEquiv_unused,extendField_unused]
    split_ifs
    · exact le_rfl
    · exact hAB _

lemma plaquetteGradientMajorant_mono (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (A B : LogField n)
    (hAB : ∀l,‖A l‖≤‖B l‖) : plaquetteGradientMajorant n p A≤plaquetteGradientMajorant n p B := by
  apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  exact norm_extendField_mono n A B hAB (linkAt p i)

/-- Deleting distant exterior coordinates can only decrease the squared
mean budgets. Integrated means use exactly the same normalized law. -/
lemma norm_frozenMeanField_collar_le (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (l : CoTreeLink n) :
    ‖frozenMeanField n β r s (collarExterior n s b) l‖≤‖frozenMeanField n β r s b l‖ := by
  by_cases hl : l∈s
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_left hl]
    rw [frozenSmallFieldLaw_eq_collar n β s b hr hrπ hb]
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_right hl,collarExterior]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (b l)

/-- Every retained collar coordinate is paid by the corresponding full frozen mean. -/
lemma norm_collarExterior_le_frozenMean (n : ℕ) (β r : ℝ)
    (s : Finset (CoTreeLink n)) (b : LogField n) (l : CoTreeLink n) :
    ‖collarExterior n s b l‖≤‖frozenMeanField n β r s b l‖ := by
  by_cases hl : l∈interactionCollar n s
  · have hls := ((mem_interactionCollar n s l).mp hl).1
    simp only [collarExterior,ite_eq_left hl,frozenMeanField,freezeCoordinates_apply,dite_eq_right hls]
    exact le_rfl
  · simp only [collarExterior,ite_eq_right hl,norm_zero,norm_nonneg]


/-- Each fine logarithmic coordinate is zero or one independent coordinate. -/
lemma extendField_eq_zero_or_coordinate (n : ℕ) (l : Link 4 (doubleIndex n)) :
    (∀A,extendField n A l=0) ∨ ∃k : CoTreeLink n,∀A,extendField n A l=A k := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · exact Or.inl (fun A => by simp only [blockIndexEquiv_first,extendField_first])
  · exact Or.inl (fun A => by simp only [blockIndexEquiv_second,extendField_second])
  · by_cases hj : IsTree j.val
    · exact Or.inl (fun A => by simp only [blockIndexEquiv_unused,extendField_unused,dite_eq_left hj])
    · exact Or.inr ⟨⟨j,hj⟩,fun A => by simp only [blockIndexEquiv_unused,extendField_unused,dite_eq_right hj]⟩

lemma integrable_plaquetteGradientMajorant {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (μ : Measure Ω) (F : Ω → LogField n)
    (hF : ∀l,MemLp (fun ξ => extendField n (F ξ) l) 2 μ) :
    Integrable (fun ξ => plaquetteGradientMajorant n p (F ξ)) μ := by
  apply Integrable.const_mul
  exact integrable_finsetSum _ (fun i _ => (hF (linkAt p i)).norm.integrable_sq)

lemma integral_plaquetteGradientMajorant {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (β : ℝ) (μ : Measure Ω) (F : Ω → LogField n)
    (hF : ∀l,MemLp (fun ξ => extendField n (F ξ) l) 2 μ) :
    (∫ξ,β*plaquetteGradientMajorant n p (F ξ) ∂μ)=
      (16*Real.exp 4)^2*∑i : Fin 4,∫ξ,β*‖extendField n (F ξ) (linkAt p i)‖^2 ∂μ := by
  simp_rw [integral_const_mul]
  simp only [plaquetteGradientMajorant,plaquetteField_apply]
  rw [integral_const_mul,integral_finsetSum _
    (fun i _ => (hF (linkAt p i)).norm.integrable_sq),←Finset.mul_sum]
  ring

/-- Explicit shifted-mean budget of the selected exact Wilson kernel. -/
def frozenPlaquetteBudget (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (p : Plaquette 4 (doubleIndex n)) : ℝ :=
  plaquetteVarianceConstant+16384*β*plaquetteGradientMajorant n p (frozenMeanField n β r s b)

/-! ## Joint sources for zero-exterior local laws -/

open SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
lemma freeze_zero_piHalfTurn (n : ℕ) (s : Finset (CoTreeLink n)) (i : Fin 3) (A : s → Vector) :
    freezeCoordinates s (0 : LogField n) (piHalfTurn i A)=
      fun l => halfTurn i (freezeCoordinates s (0 : LogField n) A l) := by
  funext l
  simp only [freezeCoordinates_apply]
  split_ifs <;> simp only [piHalfTurn_apply,Pi.zero_apply,map_zero]

/-- The exact Wilson--Haar Hamiltonian with a finite quadratic source. -/
def quadraticSourceHamiltonian (n : ℕ) (β t : ℝ) (S : Finset (CoTreeLink n)) (A : LogField n) : ℝ :=
  hamiltonian n β 1 A-t*β*blockSquareSource S A
/-- The normalized local law with zero exterior and the displayed source. -/
def frozenQuadraticSourceLaw (n : ℕ) (β r t : ℝ) (s S : Finset (CoTreeLink n)) : Measure (s → Vector) :=
  (volume.restrict (Metric.ball 0 r)).tilted
    (fun A => -quadraticSourceHamiltonian n β t S (freezeCoordinates s 0 A))

lemma quadraticSourceHamiltonian_halfTurn (n : ℕ) (β t : ℝ) (S : Finset (CoTreeLink n))
    (i : Fin 3) (A : LogField n) :
    quadraticSourceHamiltonian n β t S (fun l => halfTurn i (A l))=quadraticSourceHamiltonian n β t S A := by
  simp only [quadraticSourceHamiltonian,hamiltonian_halfTurn,blockSquareSource,LinearIsometryEquiv.norm_map]

lemma measurePreserving_piHalfTurn_frozenQuadraticSourceLaw (n : ℕ) (β r t : ℝ)
    (s S : Finset (CoTreeLink n)) (i : Fin 3) :
    MeasurePreserving (piHalfTurn (ι := s) i) (frozenQuadraticSourceLaw n β r t s S)
      (frozenQuadraticSourceLaw n β r t s S) := by
  have h := measurePreserving_tilted_equiv (piHalfTurn (ι := s) i).toHomeomorph.toMeasurableEquiv
    (measurePreserving_piHalfTurn_ball i r)
    (fun A : s → Vector => quadraticSourceHamiltonian n β t S (freezeCoordinates s 0 A))
  have he : (fun A : s → Vector => -quadraticSourceHamiltonian n β t S
      (freezeCoordinates s 0 ((piHalfTurn (ι := s) i).toHomeomorph.toMeasurableEquiv A)))=
      (fun A : s → Vector => -quadraticSourceHamiltonian n β t S (freezeCoordinates s 0 A)) := by
    funext A
    rw [show ((piHalfTurn (ι := s) i).toHomeomorph.toMeasurableEquiv A)=piHalfTurn i A from rfl,
      freeze_zero_piHalfTurn,quadraticSourceHamiltonian_halfTurn]
  rw [he] at h
  exact h

lemma frozenQuadraticSourceLaw_coordinate_mean_zero (n : ℕ) (β r t : ℝ)
    (s S : Finset (CoTreeLink n)) (l : s) (j : Fin 3) :
    (∫A : s → Vector,A l j ∂frozenQuadraticSourceLaw n β r t s S)=0 := by
  obtain ⟨i,hi⟩ := exists_ne j
  have h := (measurePreserving_piHalfTurn_frozenQuadraticSourceLaw n β r t s S i).integral_comp
    (piHalfTurn i).toHomeomorph.measurableEmbedding (fun A : s → Vector => A l j)
  have he : (fun A : s → Vector => piHalfTurn i A l j)=(fun A : s → Vector => -A l j) := by
    funext A
    simp only [piHalfTurn_apply,halfTurn_apply,axisSign,ite_eq_right (Ne.symm hi),neg_one_mul]
  rw [he,integral_neg] at h
  linarith

lemma contDiffAt_quadraticSourceHamiltonian (n : ℕ) (β t : ℝ) (S : Finset (CoTreeLink n))
    {A : LogField n} (hA : ‖A‖<Real.pi) : ContDiffAt ℝ 2 (quadraticSourceHamiltonian n β t S) A := by
  have hf : ContDiffAt ℝ 2 (hamiltonian n β 1) A := (contDiffAt_hamiltonian_identity n β
    (fun l => (norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)
  have hq : ContDiff ℝ 2 (fun A : LogField n => (t*β)*blockSquareSource S A) :=
    contDiff_const.mul ((contDiff_blockSquareSource (κ := Fin 3) S).of_le (by simp))
  exact hf.sub hq.contDiffAt

lemma hessian_quadraticSourceHamiltonian (n : ℕ) (β t : ℝ) (S : Finset (CoTreeLink n))
    {A : LogField n} (hA : ‖A‖<Real.pi) (w : LogField n) :
    fderiv ℝ (fderiv ℝ (quadraticSourceHamiltonian n β t S)) A w w=
      fderiv ℝ (fderiv ℝ (hamiltonian n β 1)) A w w-t*β*(2*blockSquareSource S w) := by
  have hf : ContDiffAt ℝ 2 (hamiltonian n β 1) A := (contDiffAt_hamiltonian_identity n β
    (fun l => (norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)
  have hq : ContDiff ℝ 2 (blockSquareSource (κ := Fin 3) S) := (contDiff_blockSquareSource (κ := Fin 3) S).of_le (by simp)
  have h := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => LogField n) ℝ => L (fun _ => w))
    (iteratedFDeriv_sub_apply hf ((contDiff_const (c := t*β)).mul hq).contDiffAt)
  simp only [sub_apply,iteratedFDeriv_two_apply] at h
  rw [hessian_const_mul _ _ hq,hessian_blockSquareSource] at h
  exact h

theorem quadraticSourceHamiltonian_coercive (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hrr : r≤fluctuationRadius)
    (S : Finset (CoTreeLink n)) {A : LogField n} (hA : ‖A‖≤2*r) (w : LogField n) :
    (β/32768)*(∑l : CoTreeLink n,‖w l‖^2)≤
      fderiv ℝ (fderiv ℝ (quadraticSourceHamiltonian n β t S)) A w w := by
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  have hAπ : ‖A‖<Real.pi := by have h := hrr.trans fluctuationRadius_le_one;linarith [Real.two_le_pi]
  have hh := hamiltonian_hessian_coercive n hβ
    (hA.trans (show 2*r≤actionRadius by unfold fluctuationRadius at hrr;linarith [actionRadius_pos])) w
  simp only [iteratedFDeriv_two_apply] at hh
  have hq : blockSquareSource S w≤∑l : CoTreeLink n,‖w l‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hq0 : 0≤∑l : CoTreeLink n,‖w l‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have htβ : 2*t*β≤β/32768 := by
    have h := mul_le_mul_of_nonneg_right (show 2*t≤1/32768 by linarith) hβ0
    nlinarith only [h]
  have hsmall := (mul_le_mul_of_nonneg_left hq (show 0≤2*t*β by positivity)).trans
    (mul_le_mul_of_nonneg_right htβ hq0)
  rw [hessian_quadraticSourceHamiltonian n β t S hAπ]
  nlinarith only [hh,hsmall]

lemma frozenQuadraticSourceLaw_probability (n : ℕ) (β t : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s S : Finset (CoTreeLink n)) :
    IsProbabilityMeasure (frozenQuadraticSourceLaw n β r t s S) := by
  apply ball_tilted_probability _ hr
  intro A hA
  have hn : ‖freezeCoordinates s (0 : LogField n) A‖≤r :=
    norm_freezeCoordinates_le s 0 A hr.le
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA) (by intro l hl;simp only [Pi.zero_apply,norm_zero];exact hr.le)
  exact ((contDiffAt_quadraticSourceHamiltonian n β t S (hn.trans_lt hrπ)).continuousAt.comp
    (contDiff_freezeCoordinates (k := 2) s (0 : LogField n)).continuous.continuousAt).continuousWithinAt

theorem frozenQuadraticSourceLaw_variance_linear_le (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s S : Finset (CoTreeLink n)) (L : (s → Vector) →L[ℝ] ℝ) :
    _root_.ProbabilityTheory.variance L (frozenQuadraticSourceLaw n β r t s S)≤(32768/β)*‖L‖^2 := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hrπ : 2*r<Real.pi := by have h := hrr.trans fluctuationRadius_le_one;linarith [Real.two_le_pi]
  have := frozenQuadraticSourceLaw_probability n β t hr (by linarith) s S
  have h := euclideanBlock_fiber_variance_le hr hrπ (quadraticSourceHamiltonian n β t S)
    (fun A hA => contDiffAt_quadraticSourceHamiltonian n β t S hA)
    (show 0<β/32768 by positivity)
    (fun A hA w => quadraticSourceHamiltonian_coercive n hβ ht htop hrr S hA w)
    s 0 (by intro l hl;simp only [Pi.zero_apply,norm_zero];exact hr.le)
    L (fun _ => ‖L‖^2) L.contDiff contDiff_const (by
      intro A _
      rw [ContinuousLinearMap.fderiv]
      exact sum_blockBasis_sq_le_opNorm_sq L)
  change _root_.ProbabilityTheory.variance L (frozenQuadraticSourceLaw n β r t s S)≤
    (∫A,‖L‖^2 ∂frozenQuadraticSourceLaw n β r t s S)/(β/32768) at h
  simp only [integral_const,probReal_univ,one_smul] at h
  convert h using 1
  ring

lemma frozenQuadraticSourceLaw_ae_ball (n : ℕ) (β r t : ℝ) (s S : Finset (CoTreeLink n)) :
    ∀ᵐA ∂frozenQuadraticSourceLaw n β r t s S,‖A‖<r := by
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with A hA
  simpa only [Metric.mem_ball,dist_zero_right] using hA

lemma frozenQuadraticSourceLaw_memLp {V : Type*} [NormedAddCommGroup V]
    (n : ℕ) (β t : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s S : Finset (CoTreeLink n)) (F : (s → Vector) → V) (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp F p (frozenQuadraticSourceLaw n β r t s S) := by
  have := frozenQuadraticSourceLaw_probability n β t hr hrπ s S
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : s → Vector) r).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [frozenQuadraticSourceLaw_ae_ball n β r t s S] with A hA
  exact hC A (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA.le)

lemma frozenQuadraticSourceLaw_coordinate_variance_le (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s S : Finset (CoTreeLink n)) (l : s) (j : Fin 3) :
    _root_.ProbabilityTheory.variance (fun A : s → Vector => A l j)
      (frozenQuadraticSourceLaw n β r t s S)≤32768/β := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have h := frozenQuadraticSourceLaw_variance_linear_le n hβ ht htop hr hrr s S (blockCoordinate l j)
  have hn := norm_blockCoordinate_le l j
  have hs : ‖blockCoordinate l j‖^2≤1 := by nlinarith [norm_nonneg (blockCoordinate l j)]
  exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (by positivity : 0≤32768/β))

lemma frozenQuadraticSourceLaw_link_secondMoment_le (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s S : Finset (CoTreeLink n)) (l : s) :
    β*(∫A : s → Vector,‖A l‖^2 ∂frozenQuadraticSourceLaw n β r t s S)≤98304 := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have := frozenQuadraticSourceLaw_probability n β t hr hrπ s S
  have hb (j : Fin 3) : β*(∫A : s → Vector,(A l j)^2 ∂frozenQuadraticSourceLaw n β r t s S)≤32768 := by
    have h := frozenQuadraticSourceLaw_coordinate_variance_le n hβ ht htop hr hrr s S l j
    have hm : Measurable (fun A : s → Vector => A l j) := (blockCoordinate l j).continuous.measurable
    rw [_root_.ProbabilityTheory.variance_of_integral_eq_zero
      hm.aemeasurable
      (frozenQuadraticSourceLaw_coordinate_mean_zero n β r t s S l j)] at h
    have hh := (le_div_iff₀ hβ0).mp h
    nlinarith
  have hi (j : Fin 3) : Integrable (fun A : s → Vector => (A l j)^2)
      (frozenQuadraticSourceLaw n β r t s S) :=
    (frozenQuadraticSourceLaw_memLp n β t hr hrπ s S _ (by fun_prop) 1).integrable le_rfl
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun j _ => hi j),Finset.mul_sum]
  calc
    _ ≤∑_j : Fin 3,(32768:ℝ) := Finset.sum_le_sum (fun j _ => hb j)
    _ =_ := by norm_num

lemma frozenQuadraticSourceLaw_source_mean_le (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s S : Finset (CoTreeLink n)) :
    (∫A : s → Vector,β*blockSquareSource S (freezeCoordinates s (0 : LogField n) A)
      ∂frozenQuadraticSourceLaw n β r t s S)≤98304*(S.card:ℝ) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have := frozenQuadraticSourceLaw_probability n β t hr hrπ s S
  have hc : Continuous (fun A : s → Vector => freezeCoordinates s (0 : LogField n) A) :=
    (contDiff_freezeCoordinates (k := 2) s (0 : LogField n)).continuous
  have hi (l : CoTreeLink n) : Integrable (fun A : s → Vector => ‖freezeCoordinates s (0 : LogField n) A l‖^2)
      (frozenQuadraticSourceLaw n β r t s S) :=
    (frozenQuadraticSourceLaw_memLp n β t hr hrπ s S _ ((continuous_apply l).comp hc |>.norm |>.pow 2) 1).integrable le_rfl
  have hb (l : CoTreeLink n) : β*(∫A : s → Vector,‖freezeCoordinates s (0 : LogField n) A l‖^2
      ∂frozenQuadraticSourceLaw n β r t s S)≤98304 := by
    by_cases hl : l∈s
    · simpa only [freezeCoordinates_apply,dite_eq_left hl] using
        frozenQuadraticSourceLaw_link_secondMoment_le n hβ ht htop hr hrr s S ⟨l,hl⟩
    · simp only [freezeCoordinates_apply,dite_eq_right hl,Pi.zero_apply,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero]
      norm_num
  unfold blockSquareSource
  rw [integral_const_mul,integral_finsetSum _ (fun l _ => hi l),Finset.mul_sum]
  calc
    _ ≤∑_l∈S,(98304:ℝ) := Finset.sum_le_sum (fun l _ => hb l)
    _ =_ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]

lemma frozenSmallFieldLaw_tilted_squareSource (n : ℕ) (β t : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s S : Finset (CoTreeLink n)) :
    (frozenSmallFieldLaw n β r s 0).tilted
      (fun A => t*(β*blockSquareSource S (freezeCoordinates s (0 : LogField n) A)))=
      frozenQuadraticSourceLaw n β r t s S := by
  have hi : Integrable (fun A : s → Vector => Real.exp (-hamiltonian n β 1 (freezeCoordinates s (0 : LogField n) A)))
      (volume.restrict (Metric.ball 0 r)) :=
    Integrable.of_integral_ne_zero (frozenPartition_pos n β hr hrπ s 0
      (by intro l hl;simp only [Pi.zero_apply,norm_zero];exact Real.pi_pos)).ne'
  unfold frozenSmallFieldLaw frozenQuadraticSourceLaw
  rw [tilted_tilted hi]
  congr 1
  funext A
  simp only [Pi.add_apply,quadraticSourceHamiltonian]
  ring

/-- A joint source bound for the exact zero-exterior Wilson law; the constants
are independent of the integration region, the source support and the volume. -/
theorem frozenSmallFieldLaw_zero_source_le (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s S : Finset (CoTreeLink n)) :
    (∫A : s → Vector,Real.exp (t*β*blockSquareSource S (freezeCoordinates s (0 : LogField n) A))
      ∂frozenSmallFieldLaw n β r s 0)≤Real.exp (98304*t*(S.card:ℝ)) := by
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hb : ∀l∉s,‖(0 : LogField n) l‖≤r := by intro l hl;simp only [Pi.zero_apply,norm_zero];exact hr.le
  have := frozenSmallFieldLaw_probability n β hr hrr s 0 hb
  let X (A : s → Vector) := β*blockSquareSource S (freezeCoordinates s (0 : LogField n) A)
  have hX : Continuous X := continuous_const.mul
    ((contDiff_blockSquareSource (κ := Fin 3) S).continuous.comp (contDiff_freezeCoordinates (k := 2) s (0 : LogField n)).continuous)
  have hi (u : ℝ) : Integrable (fun A => Real.exp (u*X A)) (frozenSmallFieldLaw n β r s 0) :=
    (frozenSmallFieldLaw_memLp n β hr hrr s 0 hb _ (continuous_const.mul hX).rexp 1).integrable le_rfl
  have h := exponentialMoment_le_of_tiltedMean (frozenSmallFieldLaw n β r s 0) X
    (fun A => mul_nonneg hβ0.le (blockSquareSource_nonneg S _)) hi ht (K := 98304*(S.card:ℝ)) (by
      intro u hu
      rw [show (fun A => u*X A)=(fun A => u*(β*blockSquareSource S (freezeCoordinates s (0 : LogField n) A))) from rfl,
        frozenSmallFieldLaw_tilted_squareSource n β u hr hrπ s S]
      exact frozenQuadraticSourceLaw_source_mean_le n hβ hu.1 (hu.2.trans htop) hr hrr s S)
  convert h using 1
  · congr 1;funext A;dsimp [X];ring
  · congr 1;ring


section HaarReferenceConversion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments

lemma log_productJacobian_freeze_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (b : ι → Vector) (hb : ∀l∉s,‖b l‖<Real.pi)
    (A : s → Vector) (hA : ∀l,‖A l‖<Real.pi) :
    Real.log (productJacobian (freezeCoordinates s b A))=
      Real.log (productJacobian A)+∑l∈sᶜ,Real.log (haarJacobian (b l)) := by
  rw [log_productJacobian_freeze s b hb A hA]
  congr 1
  exact (Finset.sum_subtype sᶜ (fun l => Finset.mem_compl) (fun l => Real.log (haarJacobian (b l)))).symm

/-- The actual conditional Haar normalizer is the logarithmic Wilson integral
with its exterior Jacobian and reference normalizer both retained. -/
theorem average_smallHaar_eq_frozenPartition (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) :
    let _ := smallHaar_probability hr hrπ
    average (smallHaar r) sᶜ (reducedWeight n β 1) (expField n b)=
      Real.exp (-(∑l∈sᶜ,Real.log (haarJacobian (b l))))*
        (∫A in Metric.ball (0 : s → Vector) r,Real.exp (-hamiltonian n β 1 (freezeCoordinates s b A)))/
          (∫A in Metric.ball (0 : s → Vector) r,productJacobian A) := by
  have := smallHaar_probability hr hrπ
  let μ : Measure (s → Vector) := volume.restrict (Metric.ball 0 r)
  let J := ∫A in Metric.ball (0 : s → Vector) r,productJacobian A
  let C := ∑l∈sᶜ,Real.log (haarJacobian (b l))
  let W := frozenGroupWeight n β s (expField n b)
  have hm := measurePreserving_pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : s => smallHaar r) (fun _ => measurePreserving_smallHaar hrπ)
  have hmap := integral_map (μ := Measure.pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))) hm.measurable.aemeasurable W.continuous.measurable.aestronglyMeasurable
  rw [hm.map_eq,pi_cond_logHaar_ball_eq hr hrπ] at hmap
  dsimp only
  rw [average_apply,integral_pin_compl]
  change (∫u,W u ∂Measure.pi (fun _ : s => smallHaar r))=_
  rw [hmap,integral_tilted]
  have hp : ∀ᵐA ∂μ,0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro l hl
    have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
  have heJ : (∫A,Real.exp (Real.log (productJacobian A)) ∂μ)=J :=
    integral_congr_ae (hp.mono (fun A hA => Real.exp_log hA))
  change (∫A,(Real.exp (Real.log (productJacobian A))/(∫A,Real.exp (Real.log (productJacobian A)) ∂μ))*
    W (fun l => expChart (A l)) ∂μ)=_
  rw [heJ]
  have hprod : (fun A : s → Vector => (Real.exp (Real.log (productJacobian A))/J)*W (fun l => expChart (A l)))=ᵐ[μ]
      (fun A => Real.exp (-C)*Real.exp (-hamiltonian n β 1 (freezeCoordinates s b A))/J) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : ∀l : s,‖A l‖<Real.pi := by
      intro l
      have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
    have hW : W (fun l => expChart (A l))=Real.exp (-β*action n 1 (freezeCoordinates s b A)) := by
      change reducedWeight n β 1 (Function.updateFinset (expField n b) s (fun l => expChart (A l)))=_
      rw [←expField_freeze]
      exact reducedWeight_eq_exp_action n β 1 _
    rw [hW]
    have hexp : Real.exp (Real.log (productJacobian A))*Real.exp (-β*action n 1 (freezeCoordinates s b A))=
        Real.exp (-C)*Real.exp (-hamiltonian n β 1 (freezeCoordinates s b A)) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      simp only [hamiltonian,log_productJacobian_freeze_finset s b hb A ha,C]
      ring
    calc
      _ = (Real.exp (Real.log (productJacobian A))*Real.exp (-β*action n 1 (freezeCoordinates s b A)))/J := by ring
      _ = _ := by rw [hexp]
  rw [integral_congr_ae hprod,integral_div,integral_const_mul]

end HaarReferenceConversion

/-! ## Curvature-small patches at arbitrary retained backgrounds

Left translation of the independent co-tree variables preserves Haar measure,
the retained field and the exact conditional normalizer. A relative action
provides a coercive comparison; the full derivative correction back to the
Wilson action is bounded by the background plaquette curvature. Only
plaquettes touched by the tangent field need satisfy the curvature bound.
The linear score retains its background-energy contribution.
-/

namespace RelativeBackground
open _root_.ProbabilityTheory

def plaquetteHolonomy (R : Fin 4 → SU2) (A : PlaquetteVector) : ℍ :=
  orderedExpInterleave plaquetteTangent ![R 0,R 1*(R 2)⁻¹,(R 3)⁻¹,1] A

theorem plaquetteHolonomy_eq (R : Fin 4 → SU2) (A : PlaquetteVector) :
    plaquetteHolonomy R A=quaternion (holonomy (fun i => expChart (A i)*R i)) := by
  have hn (q : ℍ) : NormedSpace.exp (-q)=(NormedSpace.exp q)⁻¹ :=
    NormedSpace.exp_neg_of_mem_ball ℝ (by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _)
  simp [plaquetteHolonomy,orderedExpInterleave,plaquetteTangent,holonomy,
    quaternion_mul,quaternion_inv,quaternion_expChart,hn,mul_assoc]

theorem contDiff_plaquetteHolonomy (R : Fin 4 → SU2) : ContDiff ℝ ω (plaquetteHolonomy R) :=
  contDiff_orderedExpInterleave _ _

theorem norm_iteratedFDeriv_plaquetteHolonomy (R : Fin 4 → SU2) (A : PlaquetteVector) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (plaquetteHolonomy R) A‖≤4^k*Real.exp (4*‖A‖) :=
  norm_iteratedFDeriv_orderedExpInterleave _ norm_plaquetteTangent_le _ _ _

def plaquette (R : Fin 4 → SU2) (A : PlaquetteVector) : ℝ := 1-realCLM (plaquetteHolonomy R A)

theorem plaquette_eq (R : Fin 4 → SU2) (A : PlaquetteVector) :
    plaquette R A=SU2WilsonBlockIntegration.potential (holonomy (fun i => expChart (A i)*R i)) := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  simp only [plaquette,plaquetteHolonomy_eq,realCLM_apply]

theorem contDiff_plaquette (R : Fin 4 → SU2) : ContDiff ℝ ω (plaquette R) :=
  contDiff_const.sub (realCLM.contDiff.comp (contDiff_plaquetteHolonomy R))

def relativePlaquette (R : Fin 4 → SU2) (A : PlaquetteVector) : ℝ :=
  1-realCLM (quaternionRightCLM (quaternion (holonomy R)⁻¹) (plaquetteHolonomy R A))

theorem relativePlaquette_eq (R : Fin 4 → SU2) (A : PlaquetteVector) :
    relativePlaquette R A=SU2WilsonBlockIntegration.potential
      (holonomy (fun i => expChart (A i)*R i)*(holonomy R)⁻¹) := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  simp only [relativePlaquette,quaternionRightCLM_apply,plaquetteHolonomy_eq,realCLM_apply,
    quaternion_mul,quaternion_inv]

theorem contDiff_relativePlaquette (R : Fin 4 → SU2) : ContDiff ℝ ω (relativePlaquette R) :=
  contDiff_const.sub (realCLM.contDiff.comp
    ((quaternionRightCLM _).contDiff.comp (contDiff_plaquetteHolonomy R)))

theorem norm_iteratedFDeriv_one_sub_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℍ →L[ℝ] ℝ) {f : E → ℍ} (hf : ContDiff ℝ ω f) {k : ℕ} (hk : k≠0) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => 1-T (f y)) x‖≤‖T‖*‖iteratedFDeriv ℝ k f x‖ := by
  change ‖iteratedFDeriv ℝ k ((fun _ : E => (1:ℝ))-(T ∘ f)) x‖≤_
  rw [iteratedFDeriv_sub_apply contDiff_const.contDiffAt
    ((T.contDiff.comp hf).of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_of_ne hk,Pi.zero_apply,zero_sub,norm_neg]
  exact T.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)

theorem norm_iteratedFDeriv_plaquette (R : Fin 4 → SU2) {k : ℕ} (hk : k≠0) (A : PlaquetteVector) :
    ‖iteratedFDeriv ℝ k (plaquette R) A‖≤4^k*Real.exp (4*‖A‖) := by
  exact (norm_iteratedFDeriv_one_sub_clm realCLM (contDiff_plaquetteHolonomy R) hk A).trans
    ((mul_le_mul norm_realCLM_le (norm_iteratedFDeriv_plaquetteHolonomy R A k)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem plaquette_hessian_variation (R : Fin 4 → SU2) {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖iteratedFDeriv ℝ 2 (plaquette R) A-iteratedFDeriv ℝ 2 (plaquette R) 0‖≤
      64*Real.exp 4*‖A‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 (plaquette R)) :=
    (contDiff_plaquette R).differentiable_iteratedFDeriv (by decide)
  have hb : ∀ B∈Metric.closedBall (0:PlaquetteVector) 1,
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 (plaquette R)) B‖≤64*Real.exp 4 := by
    intro B hB
    rw [norm_fderiv_iteratedFDeriv]
    refine (norm_iteratedFDeriv_plaquette R (by decide : 3≠0) B).trans ?_
    have hn : ‖B‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
    norm_num only
    gcongr
    linarith
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hd x) hb
    (convex_closedBall (0:PlaquetteVector) 1)
    (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
  simpa only [sub_zero] using h

/-- The complete curvature correction, with the background holonomy retained. -/
def curvatureFunctional (R : Fin 4 → SU2) : ℍ →L[ℝ] ℝ :=
  holonomyCurvatureFunctional (holonomy R)

theorem norm_curvatureFunctional_le (R : Fin 4 → SU2) :
    ‖curvatureFunctional R‖≤‖quaternion (holonomy R)⁻¹-1‖ :=
  norm_holonomyCurvatureFunctional_le _

theorem plaquette_sub_relative (R : Fin 4 → SU2) :
    plaquette R-relativePlaquette R=curvatureFunctional R ∘ plaquetteHolonomy R := by
  funext A
  simp only [Pi.sub_apply,plaquette,relativePlaquette,Function.comp_apply,
    curvatureFunctional,holonomyCurvatureFunctional,ContinuousLinearMap.comp_apply,quaternionRightCLM_apply,mul_sub,mul_one,map_sub]
  ring

theorem iteratedFDeriv_curvature_correction (R : Fin 4 → SU2) (k : ℕ) (A : PlaquetteVector) :
    iteratedFDeriv ℝ k (plaquette R) A-iteratedFDeriv ℝ k (relativePlaquette R) A=
      (curvatureFunctional R).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (plaquetteHolonomy R) A) := by
  rw [←iteratedFDeriv_sub_apply ((contDiff_plaquette R).of_le (by simp)).contDiffAt
    ((contDiff_relativePlaquette R).of_le (by simp)).contDiffAt,plaquette_sub_relative]
  exact (curvatureFunctional R).iteratedFDeriv_comp_left (contDiff_plaquetteHolonomy R).contDiffAt (by simp)

theorem norm_curvature_correction_le (R : Fin 4 → SU2) (k : ℕ) (A : PlaquetteVector) :
    ‖iteratedFDeriv ℝ k (plaquette R) A-iteratedFDeriv ℝ k (relativePlaquette R) A‖≤
      ‖quaternion (holonomy R)⁻¹-1‖*(4^k*Real.exp (4*‖A‖)) := by
  rw [iteratedFDeriv_curvature_correction]
  exact ((curvatureFunctional R).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul (norm_curvatureFunctional_le R) (norm_iteratedFDeriv_plaquetteHolonomy R A k)
      (norm_nonneg _) (norm_nonneg _))

/-- Left translation preserves the exact retained field. -/
def translatedField (n : ℕ) (v : Field n) (A : LogField n) : Field n := fun l => expChart (A l)*v l

def translatedConfig (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) : FineConfig n :=
  sectionField n c (translatedField n v A)

@[simp] theorem translatedConfig_zero (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    translatedConfig n c v 0=sectionField n c v := by
  change sectionField n c (fun l => expChart ((0:LogField n) l)*v l)=_
  simp only [Pi.zero_apply,expChart_zero,one_mul]

@[simp] theorem block_translatedConfig (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) :
    blockField (translatedConfig n c v A)=c := block_sectionField n c _

theorem translatedConfig_eq (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n)
    (l : Link 4 (doubleIndex n)) :
    translatedConfig n c v A l=expChart (extendField n A l)*sectionField n c v l := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,extendField_first,expChart_zero,translatedConfig,
      sectionField,chart_first,rawJoin_first,Pi.one_apply,one_mul]
  · simp only [blockIndexEquiv_second,extendField_second,expChart_zero,translatedConfig,
      sectionField,chart_second,rawJoin_first,Pi.one_apply,inv_one,one_mul]
  · simp only [blockIndexEquiv_unused,extendField_unused,translatedConfig,sectionField,chart_unused]
    split_ifs with h
    · rw [rawJoin_tree n (1,1) _ j h,rawJoin_tree n (1,1) _ j h]
      simp
    · rw [rawJoin_cotree n (1,1) _ j h,rawJoin_cotree n (1,1) _ j h]
      rfl

def backgroundPlaquette (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) : Fin 4 → SU2 := fun i => sectionField n c v (linkAt p i)

def translatedAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) : ℝ :=
  totalAction (doubleIndex n) (translatedConfig n c v A)

def relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) : ℝ :=
  ∑ p : Plaquette 4 (doubleIndex n),relativePlaquette (backgroundPlaquette n c v p) (plaquetteField n p A)

theorem translatedAction_eq_sum (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) :
    translatedAction n c v A=∑ p : Plaquette 4 (doubleIndex n),
      plaquette (backgroundPlaquette n c v p) (plaquetteField n p A) := by
  rw [translatedAction,totalAction_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [plaquette_eq]
  refine congrArg SU2WilsonBlockIntegration.potential (congrArg StrongCouplingCrossing.holonomy ?_)
  funext i
  exact translatedConfig_eq n c v A _

theorem contDiff_translatedAction (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    ContDiff ℝ ω (translatedAction n c v) := by
  rw [show translatedAction n c v=(fun A => ∑ p : Plaquette 4 (doubleIndex n),
    plaquette (backgroundPlaquette n c v p) (plaquetteField n p A)) from funext (translatedAction_eq_sum n c v)]
  exact ContDiff.sum (fun p _ => (contDiff_plaquette _).comp (plaquetteField n p).contDiff)

theorem contDiff_relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    ContDiff ℝ ω (relativeAction n c v) :=
  ContDiff.sum (fun p _ => (contDiff_relativePlaquette _).comp (plaquetteField n p).contDiff)

@[simp] theorem relativeAction_zero (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    relativeAction n c v 0=0 := by
  unfold relativeAction
  apply Finset.sum_eq_zero
  intro p hp
  rw [map_zero,relativePlaquette_eq]
  simp only [Pi.zero_apply,expChart_zero,one_mul,mul_inv_cancel]
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
  simp

theorem relativeAction_nonneg (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) :
    0≤relativeAction n c v A := by
  apply Finset.sum_nonneg
  intro p hp
  rw [relativePlaquette_eq]
  exact (SU2WilsonBlockIntegration.potential_bounds _).1

theorem relativeAction_eq_sum (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) :
    relativeAction n c v A=∑ p : Plaquette 4 (doubleIndex n),
      SU2WilsonBlockIntegration.potential
        (holonomy (fun i => translatedConfig n c v A (linkAt p i))*
          (holonomy (backgroundPlaquette n c v p))⁻¹) := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [relativePlaquette_eq]
  simp only [translatedConfig_eq,plaquetteField_apply,backgroundPlaquette]

theorem coordinateAction_le_relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) :
    coordinateAction n (expField n A)≤6553600*relativeAction n c v A := by
  have hb := sectionField_pair_energy_le n c (translatedField n v A) v
  have he (l : Link 4 (doubleIndex n)) :
      sectionField n c (translatedField n v A) l*(sectionField n c v l)⁻¹=
        sectionConfig n 1 A l := by
    change translatedConfig n c v A l*(sectionField n c v l)⁻¹=_
    rw [translatedConfig_eq,mul_inv_cancel_right,sectionConfig_identity]
  simp only [he,length_sq_potential,←Finset.mul_sum] at hb
  change 4*(∑ l : Link 4 (doubleIndex n),SU2WilsonBlockIntegration.potential
    (sectionField n 1 (expField n A) l))≤_ at hb
  rw [sum_section_potential] at hb
  change 4*coordinateAction n (expField n A)≤6553600*(4*∑ p : Plaquette 4 (doubleIndex n),
    SU2WilsonBlockIntegration.potential
      (holonomy (fun i => translatedConfig n c v A (linkAt p i))*
        (holonomy (backgroundPlaquette n c v p))⁻¹)) at hb
  rw [←relativeAction_eq_sum] at hb
  linarith

open Filter
open scoped Topology

theorem tendsto_relativeAction_div_square (n : ℕ) (c : CoarseConfig n) (v : Field n) (h : LogField n) :
    Tendsto (fun t : ℝ => relativeAction n c v (t • h)/t^2) (𝓝[≠] 0)
      (𝓝 (iteratedFDeriv ℝ 2 (relativeAction n c v) 0 (fun _ => h)/2)) := by
  let L : ℝ →L[ℝ] LogField n := (ContinuousLinearMap.id ℝ ℝ).smulRight h
  have hf : ContDiff ℝ 2 ((relativeAction n c v) ∘ L) :=
    ((contDiff_relativeAction n c v).comp L.contDiff).of_le (by simp)
  have hm : IsLocalMin ((relativeAction n c v) ∘ L) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [Function.comp_apply,map_zero,relativeAction_zero] using relativeAction_nonneg n c v (L t)
  have h0 : ((relativeAction n c v) ∘ L) 0=0 := by simp
  have hi : iteratedDeriv 2 ((relativeAction n c v) ∘ L) 0=
      iteratedFDeriv ℝ 2 (relativeAction n c v) 0 (fun _ => h) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right (contDiff_relativeAction n c v) 0 (by simp)]
    simp [L]
  have ht := tendsto_div_square_of_contDiff hf h0 hm.deriv_eq_zero
  rw [hi] at ht
  exact ht

/-- The comparison Hessian has a fixed gap at every retained background. -/
theorem relativeAction_hessian_zero_coercive (n : ℕ) (c : CoarseConfig n) (v : Field n) (h : LogField n) :
    (∑ l : CoTreeLink n,‖h l‖^2)/6553600≤
      iteratedFDeriv ℝ 2 (relativeAction n c v) 0 (fun _ => h) := by
  have hh := (tendsto_relativeAction_div_square n c v h).const_mul 6553600
  have hc := tendsto_coordinateAction_div_square n h
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      coordinateAction n (expField n (t • h))/t^2≤6553600*(relativeAction n c v (t • h)/t^2) := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
      (coordinateAction_le_relativeAction n c v (t • h)) (sq_nonneg t)
  have hle := le_of_tendsto_of_tendsto hc hh he
  linarith

theorem iteratedFDeriv_translatedAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) (k : ℕ) :
    iteratedFDeriv ℝ k (translatedAction n c v) A=
      ∑ p : Plaquette 4 (doubleIndex n),
        (iteratedFDeriv ℝ k (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p A)).compContinuousLinearMap
          (fun _ => plaquetteField n p) := by
  rw [show translatedAction n c v=(fun B => ∑ p : Plaquette 4 (doubleIndex n),
    (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p B)) from funext (translatedAction_eq_sum n c v)]
  rw [iteratedFDeriv_fun_sum_apply (f := fun p B => (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p B)) (fun p _ =>
    (((contDiff_plaquette (backgroundPlaquette n c v p)).comp (plaquetteField n p).contDiff).of_le (by simp)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro p _
  exact (plaquetteField n p).iteratedFDeriv_comp_right (contDiff_plaquette (backgroundPlaquette n c v p)) A (by simp)

theorem translatedAction_hessian_variation (n : ℕ) (c : CoarseConfig n) (v : Field n) {A : LogField n} (hA : ‖A‖≤1) (h : LogField n) :
    |iteratedFDeriv ℝ 2 (translatedAction n c v) A (fun _ => h)-
      iteratedFDeriv ℝ 2 (translatedAction n c v) 0 (fun _ => h)|≤
      4096*Real.exp 4*‖A‖*(∑ l : CoTreeLink n,‖h l‖^2) := by
  have hp (p : Plaquette 4 (doubleIndex n)) :
      |iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) 0 (fun _ => plaquetteField n p h)|≤
       (64*Real.exp 4*‖A‖)*‖plaquetteField n p h‖^2 := by
    have hn := plaquette_hessian_variation (backgroundPlaquette n c v p) ((norm_plaquetteField_apply_le n p A).trans hA)
    have hv := (iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p A)-
      iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) 0).le_opNorm (fun _ : Fin 2 => plaquetteField n p h)
    simp only [sub_apply,Real.norm_eq_abs,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] at hv
    refine hv.trans ?_
    gcongr
    exact hn.trans (by gcongr;exact norm_plaquetteField_apply_le n p A)
  rw [iteratedFDeriv_translatedAction,iteratedFDeriv_translatedAction]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n),
      |iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) 0 (fun _ => plaquetteField n p h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (64*Real.exp 4*‖A‖)*∑ p : Plaquette 4 (doubleIndex n),‖plaquetteField n p h‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p _ => hp p)
    _ ≤ (64*Real.exp 4*‖A‖)*(64*∑ l : CoTreeLink n,‖h l‖^2) := by
      gcongr
      exact sum_plaquetteField_square_le n h
    _ = _ := by ring

theorem iteratedFDeriv_relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (A : LogField n) (k : ℕ) :
    iteratedFDeriv ℝ k (relativeAction n c v) A=
      ∑ p : Plaquette 4 (doubleIndex n),
        (iteratedFDeriv ℝ k (relativePlaquette (backgroundPlaquette n c v p)) (plaquetteField n p A)).compContinuousLinearMap
          (fun _ => plaquetteField n p) := by
  rw [show relativeAction n c v=(fun B => ∑ p : Plaquette 4 (doubleIndex n),
    (relativePlaquette (backgroundPlaquette n c v p)) (plaquetteField n p B)) from rfl]
  rw [iteratedFDeriv_fun_sum_apply (f := fun p B => (relativePlaquette (backgroundPlaquette n c v p)) (plaquetteField n p B)) (fun p _ =>
    (((contDiff_relativePlaquette (backgroundPlaquette n c v p)).comp (plaquetteField n p).contDiff).of_le (by simp)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro p _
  exact (plaquetteField n p).iteratedFDeriv_comp_right (contDiff_relativePlaquette (backgroundPlaquette n c v p)) A (by simp)

def curvatureSize (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) : ℝ :=
  ‖quaternion (holonomy (backgroundPlaquette n c v p))⁻¹-1‖

theorem translatedAction_hessian_curvature_sum (n : ℕ) (c : CoarseConfig n) (v : Field n) (h : LogField n) :
    |iteratedFDeriv ℝ 2 (translatedAction n c v) 0 (fun _ => h)-
      iteratedFDeriv ℝ 2 (relativeAction n c v) 0 (fun _ => h)|≤
      16*∑ p : Plaquette 4 (doubleIndex n),curvatureSize n c v p*‖plaquetteField n p h‖^2 := by
  have hp (p : Plaquette 4 (doubleIndex n)) :
      |iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) 0 (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (relativePlaquette (backgroundPlaquette n c v p)) 0 (fun _ => plaquetteField n p h)|≤
       (16*curvatureSize n c v p)*‖plaquetteField n p h‖^2 := by
    have hn := norm_curvature_correction_le (backgroundPlaquette n c v p) 2 0
    norm_num only [norm_zero,mul_zero,Real.exp_zero,mul_one,pow_succ,pow_zero] at hn
    have hv := (iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) 0-
      iteratedFDeriv ℝ 2 (relativePlaquette (backgroundPlaquette n c v p)) 0).le_opNorm
      (fun _ : Fin 2 => plaquetteField n p h)
    simp only [sub_apply,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    simpa only [curvatureSize,mul_comm] using hn
  rw [iteratedFDeriv_translatedAction,iteratedFDeriv_relativeAction]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n),
      |iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) 0 (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (relativePlaquette (backgroundPlaquette n c v p)) 0 (fun _ => plaquetteField n p h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n),(16*curvatureSize n c v p)*‖plaquetteField n p h‖^2 :=
      Finset.sum_le_sum (fun p _ => hp p)
    _ = _ := by simp only [Finset.mul_sum,mul_assoc]

/-- Only plaquettes touched by the tangent field need a curvature bound. -/
theorem translatedAction_hessian_curvature_le (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (h : LogField n) {δ : ℝ} (hδ : 0≤δ)
    (hc : ∀ p,plaquetteField n p h≠0 → curvatureSize n c v p≤δ) :
    |iteratedFDeriv ℝ 2 (translatedAction n c v) 0 (fun _ => h)-
      iteratedFDeriv ℝ 2 (relativeAction n c v) 0 (fun _ => h)|≤
      1024*δ*(∑ l : CoTreeLink n,‖h l‖^2) := by
  apply (translatedAction_hessian_curvature_sum n c v h).trans
  calc
    _ ≤ 16*∑ p : Plaquette 4 (doubleIndex n),δ*‖plaquetteField n p h‖^2 := by
      apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : plaquetteField n p h=0
      · simp only [hp,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
        exact le_rfl
      · exact mul_le_mul_of_nonneg_right (hc p hp) (sq_nonneg _)
    _ = (16*δ)*∑ p : Plaquette 4 (doubleIndex n),‖plaquetteField n p h‖^2 := by
      rw [←Finset.mul_sum,mul_assoc]
    _ ≤ (16*δ)*(64*∑ l : CoTreeLink n,‖h l‖^2) :=
      mul_le_mul_of_nonneg_left (sum_plaquetteField_square_le n h) (by positivity)
    _ = _ := by ring

def curvatureRadius : ℝ := 1/(4096*6553600)
def chartRadius : ℝ := 1/(16384*6553600*Real.exp 4)

theorem curvatureRadius_pos : 0<curvatureRadius := by norm_num [curvatureRadius]
theorem chartRadius_pos : 0<chartRadius := by unfold chartRadius;positivity

theorem chartRadius_le_one : chartRadius≤1 := by
  have he : 1≤Real.exp 4 := Real.one_le_exp (by norm_num)
  unfold chartRadius
  exact (div_le_one (by positivity)).mpr (by nlinarith)

/-- Coercivity of the actual Wilson action, permitting arbitrary distant background curvature. -/
theorem translatedAction_hessian_coercive (n : ℕ) (c : CoarseConfig n) (v : Field n)
    {A : LogField n} (hA : ‖A‖≤chartRadius) (h : LogField n)
    (hc : ∀ p,plaquetteField n p h≠0 → curvatureSize n c v p≤curvatureRadius) :
    (∑ l : CoTreeLink n,‖h l‖^2)/13107200≤
      iteratedFDeriv ℝ 2 (translatedAction n c v) A (fun _ => h) := by
  have hz := relativeAction_hessian_zero_coercive n c v h
  have hc' := translatedAction_hessian_curvature_le n c v h curvatureRadius_pos.le hc
  have hv := translatedAction_hessian_variation n c v (hA.trans chartRadius_le_one) h
  have hr : 4096*Real.exp 4*chartRadius=(1:ℝ)/26214400 := by
    unfold chartRadius
    field_simp
    ring
  have hp : 4096*Real.exp 4*‖A‖*(∑ l : CoTreeLink n,‖h l‖^2)≤
      (∑ l : CoTreeLink n,‖h l‖^2)/26214400 := by
    calc
      _ ≤ 4096*Real.exp 4*chartRadius*(∑ l : CoTreeLink n,‖h l‖^2) := by gcongr
      _ = _ := by rw [hr];ring
  have hl := (abs_le.mp (hv.trans hp)).1
  have hcL := (abs_le.mp hc').1
  norm_num only [curvatureRadius] at hcL
  linarith

@[fun_prop] theorem continuous_translatedField (n : ℕ) (v : Field n) : Continuous (translatedField n v) := by
  apply continuous_pi
  intro l
  exact (continuous_expChart.comp (continuous_apply l)).mul continuous_const

@[fun_prop] theorem continuous_translatedConfig (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    Continuous (translatedConfig n c v) :=
  (continuous_sectionField n c).comp (continuous_translatedField n v)

theorem measurePreserving_translatedField (n : ℕ) (v : Field n) :
    MeasurePreserving (translatedField n v) (Measure.pi (fun _ => logHaar)) (volume : Measure (Field n)) :=
  (measurePreserving_mul_right volume v).comp (measurePreserving_expField n)

/-- The actual conditional Wilson law in a translated chart. -/
def translatedLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) : Measure (LogField n) :=
  (Measure.pi (fun _ : CoTreeLink n => logHaar)).withDensity (fun A =>
    ENNReal.ofReal (fineDensity n β (translatedConfig n c v A)/coarseDensity n β c))

theorem map_translatedField_translatedLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) :
    (translatedLaw n β c v).map (translatedField n v)=reducedLaw n β c := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (continuous_translatedField n v).measurable hs,translatedLaw,
    withDensity_apply _ ((continuous_translatedField n v).measurable hs),reducedLaw_eq,
    withDensity_apply _ hs]
  exact (measurePreserving_translatedField n v).setLIntegral_comp_preimage hs
    (show Measurable (fun w : Field n => ENNReal.ofReal
      (fineDensity n β (sectionField n c w)/coarseDensity n β c)) by fun_prop)

instance translatedLaw_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) :
    IsProbabilityMeasure (translatedLaw n β c v) where
  measure_univ := by
    have h := congrArg (fun μ : Measure (Field n) => μ Set.univ) (map_translatedField_translatedLaw n β c v)
    simpa only [Measure.map_apply (continuous_translatedField n v).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ] using h

def translatedHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (A : LogField n) : ℝ :=
  β*translatedAction n c v A-Real.log (productJacobian A)

theorem exp_neg_translatedHamiltonian {n : ℕ} (β : ℝ) (c : CoarseConfig n) (v : Field n) {A : LogField n}
    (hA : A∈logDomain (CoTreeLink n)) :
    Real.exp (-translatedHamiltonian n β c v A)=
      fineDensity n β (translatedConfig n c v A)*productJacobian A := by
  rw [translatedHamiltonian,neg_sub,Real.exp_sub,Real.exp_log (productJacobian_pos hA)]
  have he : fineDensity n β (translatedConfig n c v A)=Real.exp (-β*translatedAction n c v A) :=
    reducedWeight_eq_exp_action n β c (translatedField n v A)
  rw [he]
  simp only [neg_mul,Real.exp_neg,div_eq_mul_inv,mul_comm]

theorem translatedLaw_eq_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) :
    translatedLaw n β c v=(volume.restrict (logDomain (CoTreeLink n))).withDensity
      (fun A => ENNReal.ofReal (Real.exp (-translatedHamiltonian n β c v A)/coarseDensity n β c)) := by
  rw [translatedLaw,pi_logHaar_eq,←withDensity_mul]
  · apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_ball))] with A hA
    simp only [Pi.mul_apply]
    rw [exp_neg_translatedHamiltonian β c v hA,ENNReal.ofReal_div_of_pos (coarseDensity_pos n β c),
      ENNReal.ofReal_div_of_pos (coarseDensity_pos n β c),
      ENNReal.ofReal_mul (fineDensity_pos n β (translatedConfig n c v A)).le]
    rw [←mul_div_assoc,mul_comm (ENNReal.ofReal (productJacobian A))]
  · unfold productJacobian
    fun_prop
  · fun_prop

theorem integral_translatedLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (F : C(Field n,ℝ)) :
    (∫ A,F (translatedField n v A) ∂translatedLaw n β c v)=∫ w,F w ∂reducedLaw n β c := by
  rw [←map_translatedField_translatedLaw n β c v]
  exact (integral_map (continuous_translatedField n v).measurable.aemeasurable
    F.continuous.aestronglyMeasurable).symm

theorem translatedHamiltonian_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) {A : LogField n}
    (hA : ∀ l,‖A l‖<Real.pi) :
    translatedHamiltonian n β c v A=β*translatedAction n c v A+∑ l : CoTreeLink n,haarPotential (A l) := by
  have hm : A∈logDomain (CoTreeLink n) := fun l hl => by
    simpa only [Metric.mem_ball,dist_zero_right] using hA l
  rw [translatedHamiltonian,log_productJacobian hm]
  simp only [haarPotential,Finset.sum_neg_distrib]
  ring

theorem translatedHamiltonian_locally_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) {A : LogField n}
    (hA : ∀ l,‖A l‖<Real.pi) :
    translatedHamiltonian n β c v =ᶠ[𝓝 A] (fun B => β*translatedAction n c v B+∑ l : CoTreeLink n,haarPotential (B l)) := by
  have h : ∀ l : CoTreeLink n,∀ᶠ B : LogField n in 𝓝 A,‖B l‖<Real.pi := fun l =>
    (isOpen_lt (continuous_apply l).norm continuous_const).mem_nhds (hA l)
  filter_upwards [Filter.eventually_all.mpr h] with B hB
  exact translatedHamiltonian_eq_sum n β c v hB

theorem contDiffAt_translatedHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) {A : LogField n}
    (hc : ContDiffAt ℝ ω (translatedAction n c v) A)
    (hA : ∀ l,‖A l‖<Real.pi) : ContDiffAt ℝ ω (translatedHamiltonian n β c v) A := by
  have hj : ContDiffAt ℝ ω (fun B : LogField n => ∑ l : CoTreeLink n,haarPotential (B l)) A :=
    ContDiffAt.sum (fun l _ => ContDiffAt.comp (g := haarPotential) (f := fun B : LogField n => B l) A (contDiffAt_haarPotential (hA l)) ((ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector).contDiff.contDiffAt))
  exact ((contDiffAt_const.mul hc).add hj).congr_of_eventuallyEq
    (translatedHamiltonian_locally_eq_sum n β c v hA)

theorem iteratedFDeriv_translatedHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (A : LogField n) (k : ℕ)
    (hc : ContDiffAt ℝ ω (translatedAction n c v) A)
    (hA : ∀ l,‖A l‖<Real.pi) :
    iteratedFDeriv ℝ k (translatedHamiltonian n β c v) A=
      β • iteratedFDeriv ℝ k (translatedAction n c v) A +
      ∑ l : CoTreeLink n,(iteratedFDeriv ℝ k haarPotential (A l)).compContinuousLinearMap
        (fun _ => (ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector)) := by
  have hs : ContDiffAt ℝ k (fun B : LogField n => ∑ l : CoTreeLink n,haarPotential (B l)) A :=
    ContDiffAt.sum (fun l _ => (ContDiffAt.comp (g := haarPotential) (f := fun B : LogField n => B l) A (contDiffAt_haarPotential (hA l)) ((ContinuousLinearMap.proj l : LogField n →L[ℝ] Vector).contDiff.contDiffAt)).of_le (by simp))
  rw [((translatedHamiltonian_locally_eq_sum n β c v hA).iteratedFDeriv ℝ k).eq_of_nhds]
  change iteratedFDeriv ℝ k ((fun B : LogField n => β • translatedAction n c v B)+
    (fun B : LogField n => ∑ l : CoTreeLink n,haarPotential (B l))) A=_
  rw [iteratedFDeriv_add_apply (f := fun B : LogField n => β • translatedAction n c v B)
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

/-- The Haar contribution is absorbed at a fixed coupling, independent of the retained field. -/
def couplingThreshold : ℝ := 1677721600*Real.exp 2

theorem couplingThreshold_pos : 0<couplingThreshold := by unfold couplingThreshold;positivity

theorem translatedHamiltonian_hessian_coercive (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (c : CoarseConfig n) (v : Field n) {A : LogField n} (hA : ‖A‖≤chartRadius) (h : LogField n)
    (hc : ∀ p,plaquetteField n p h≠0 → curvatureSize n c v p≤curvatureRadius) :
    (β/26214400)*(∑ l : CoTreeLink n,‖h l‖^2)≤
      iteratedFDeriv ℝ 2 (translatedHamiltonian n β c v) A (fun _ => h) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have ha := translatedAction_hessian_coercive n c v hA h hc
  have hj := haar_hessian_form_bound n (hA.trans chartRadius_le_one) h
  have hd : ∀ l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans chartRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_translatedHamiltonian n β c v A 2 (contDiff_translatedAction n c v).contDiffAt hd]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  have hs : 0≤∑ l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_left ha hβ0.le
  have hjl := (abs_le.mp hj).1
  have he : 64*Real.exp 2≤β/26214400 := by unfold couplingThreshold at hβ;linarith
  have hem := mul_le_mul_of_nonneg_right he hs
  linarith

@[simp] theorem relativePlaquette_zero (R : Fin 4 → SU2) : relativePlaquette R 0=0 := by
  rw [relativePlaquette_eq]
  simp only [Pi.zero_apply,expChart_zero,one_mul,mul_inv_cancel]
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
  simp

theorem iteratedFDeriv_one_relativePlaquette_zero (R : Fin 4 → SU2) :
    iteratedFDeriv ℝ 1 (relativePlaquette R) 0=0 := by
  have hm : IsLocalMin (relativePlaquette R) 0 := by
    apply Filter.Eventually.of_forall
    intro A
    rw [relativePlaquette_zero,relativePlaquette_eq]
    exact (SU2WilsonBlockIntegration.potential_bounds _).1
  ext w
  simp only [iteratedFDeriv_one_apply,hm.fderiv_eq_zero,zero_apply]

/-- The background produces a linear score, paid by its curvature. -/
theorem norm_plaquette_deriv_zero_le (R : Fin 4 → SU2) :
    ‖iteratedFDeriv ℝ 1 (plaquette R) 0‖≤4*‖quaternion (holonomy R)⁻¹-1‖ := by
  have h := norm_curvature_correction_le R 1 0
  simpa only [iteratedFDeriv_one_relativePlaquette_zero,sub_zero,norm_zero,mul_zero,
    Real.exp_zero,pow_one,mul_one,mul_comm,zero_mul,one_mul] using h

theorem plaquette_deriv_variation (R : Fin 4 → SU2) {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖iteratedFDeriv ℝ 1 (plaquette R) A-iteratedFDeriv ℝ 1 (plaquette R) 0‖≤
      16*Real.exp 4*‖A‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 1 (plaquette R)) :=
    (contDiff_plaquette R).differentiable_iteratedFDeriv (by decide)
  have hb : ∀ B∈Metric.closedBall (0:PlaquetteVector) 1,
      ‖fderiv ℝ (iteratedFDeriv ℝ 1 (plaquette R)) B‖≤16*Real.exp 4 := by
    intro B hB
    rw [norm_fderiv_iteratedFDeriv]
    refine (norm_iteratedFDeriv_plaquette R (by decide : 2≠0) B).trans ?_
    have hn : ‖B‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
    norm_num only
    gcongr
    linarith
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hd x) hb
    (convex_closedBall (0:PlaquetteVector) 1)
    (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
  simpa only [sub_zero] using h

theorem norm_plaquette_deriv_le (R : Fin 4 → SU2) {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖fderiv ℝ (plaquette R) A‖≤
      4*‖quaternion (holonomy R)⁻¹-1‖+16*Real.exp 4*‖A‖ := by
  rw [←norm_iteratedFDeriv_one]
  calc
    _ ≤ ‖iteratedFDeriv ℝ 1 (plaquette R) A-iteratedFDeriv ℝ 1 (plaquette R) 0‖+
        ‖iteratedFDeriv ℝ 1 (plaquette R) 0‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith [plaquette_deriv_variation R hA,norm_plaquette_deriv_zero_le R]


theorem norm_quaternion_inv_sub_one_sq (U : SU2) :
    ‖quaternion U⁻¹-1‖^2=2*SU2WilsonBlockIntegration.potential U := by
  rw [norm_quaternion_sub_one_sq,ReflectionSource.potential_inv]

theorem curvatureSize_sq (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) :
    (curvatureSize n c v p)^2=2*SU2WilsonBlockIntegration.potential
      (holonomy (backgroundPlaquette n c v p)) := by
  rw [curvatureSize,norm_quaternion_inv_sub_one_sq]

/-- The score budget retains both the physical background energy and the fluctuation term. -/
theorem norm_plaquette_deriv_sq_le (R : Fin 4 → SU2) {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖fderiv ℝ (plaquette R) A‖^2≤
      64*SU2WilsonBlockIntegration.potential (holonomy R)+512*Real.exp 8*‖A‖^2 := by
  have h := norm_plaquette_deriv_le R hA
  have he : Real.exp 8=(Real.exp 4)^2 := by rw [←Real.exp_nat_mul];norm_num
  have hc : ‖quaternion (holonomy R)⁻¹-1‖^2=2*SU2WilsonBlockIntegration.potential (holonomy R) := by
    rw [norm_quaternion_inv_sub_one_sq]
  have hs := sq_le_sq₀ (norm_nonneg (fderiv ℝ (plaquette R) A))
    (show 0≤4*‖quaternion (holonomy R)⁻¹-1‖+16*Real.exp 4*‖A‖ by positivity)
  have hq := hs.mpr h
  rw [he]
  nlinarith [sq_nonneg (4*‖quaternion (holonomy R)⁻¹-1‖-16*Real.exp 4*‖A‖)]

theorem translatedAction_hessian_local (n : ℕ) (c : CoarseConfig n) (u : Field n) (A : LogField n) (j k : CoTreeLink n) (v w : Vector)
    (hjk : 1<dist j.val.val k.val.val) :
    iteratedFDeriv ℝ 2 (translatedAction n c u) A ![Pi.single j v,Pi.single k w]=0 := by
  rw [iteratedFDeriv_translatedAction]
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

/-! ### Local conditional laws at retained backgrounds

Only reference plaquettes touching the integrated region must have small
curvature. The retained links themselves can be far from the identity.
The conditional laws retain their Haar density and original normalization.
-/

theorem translatedAction_hessian_abs_le (n : ℕ) (c : CoarseConfig n) (v : Field n)
    {A : LogField n} (hA : ‖A‖≤1) (h : LogField n) :
    |iteratedFDeriv ℝ 2 (translatedAction n c v) A (fun _ => h)|≤
      (1024*Real.exp 4)*(∑l : CoTreeLink n,‖h l‖^2) := by
  rw [iteratedFDeriv_translatedAction]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc
    _ ≤ ∑p : Plaquette 4 (doubleIndex n),
        |iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p A)
          (fun _ => plaquetteField n p h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑p : Plaquette 4 (doubleIndex n),(16*Real.exp 4)*‖plaquetteField n p h‖^2 := by
      apply Finset.sum_le_sum
      intro p _
      have he := (iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c v p))
        (plaquetteField n p A)).le_opNorm (fun _ : Fin 2 => plaquetteField n p h)
      simp only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
      apply he.trans
      gcongr
      have hn := norm_iteratedFDeriv_plaquette (backgroundPlaquette n c v p) (by decide : 2≠0)
        (plaquetteField n p A)
      apply hn.trans
      norm_num only
      gcongr
      linarith [(norm_plaquetteField_apply_le n p A).trans hA]
    _ = (16*Real.exp 4)*∑p : Plaquette 4 (doubleIndex n),‖plaquetteField n p h‖^2 := by rw [Finset.mul_sum]
    _ ≤ (16*Real.exp 4)*(64*∑l : CoTreeLink n,‖h l‖^2) := by
      exact mul_le_mul_of_nonneg_left (sum_plaquetteField_square_le n h) (by positivity)
    _ = _ := by ring

def hessianUpperCoefficient : ℝ := 1024*Real.exp 4+64*Real.exp 2
lemma hessianUpperCoefficient_pos : 0<hessianUpperCoefficient := by unfold hessianUpperCoefficient;positivity

theorem translatedHamiltonian_hessian_upper (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (c : CoarseConfig n) (v : Field n) {A : LogField n} (hA : ‖A‖≤chartRadius) (h : LogField n) :
    iteratedFDeriv ℝ 2 (translatedHamiltonian n β c v) A (fun _ => h)≤
      (hessianUpperCoefficient*β)*(∑l : CoTreeLink n,‖h l‖^2) := by
  have hβ1 : 1≤β := by
    have he : 1≤Real.exp 2 := Real.one_le_exp (by norm_num)
    unfold couplingThreshold at hβ
    nlinarith
  have ha := (abs_le.mp (translatedAction_hessian_abs_le n c v (hA.trans chartRadius_le_one) h)).2
  have hj := (abs_le.mp (haar_hessian_form_bound n (hA.trans chartRadius_le_one) h)).2
  have hd : ∀l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans chartRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_translatedHamiltonian n β c v A 2 (contDiff_translatedAction n c v).contDiffAt hd]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  have hsum : 0≤∑l : CoTreeLink n,‖h l‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hba := mul_le_mul_of_nonneg_left ha (by linarith : 0≤β)
  have hjb := mul_le_mul_of_nonneg_right hβ1 (mul_nonneg (by positivity : 0≤64*Real.exp 2) hsum)
  unfold hessianUpperCoefficient
  nlinarith

/-- Only curvature at plaquettes touching the integrated links is restricted. -/
def CurvatureAdmissible (n : ℕ) (c : CoarseConfig n) (v : Field n) (s : Finset (CoTreeLink n)) : Prop :=
  ∀p : Plaquette 4 (doubleIndex n),(∃l∈s,l.val.val∈support p) → curvatureSize n c v p≤curvatureRadius

lemma CurvatureAdmissible.mono {n : ℕ} {c : CoarseConfig n} {u : Field n}
    {s t : Finset (CoTreeLink n)} (hs : CurvatureAdmissible n c u s) (ht : t⊆s) :
    CurvatureAdmissible n c u t := by
  rintro p ⟨l,hl,hp⟩
  exact hs p ⟨l,ht hl,hp⟩


lemma plaquetteField_insert_eq_zero (n : ℕ) (s : Finset (CoTreeLink n))
    (p : Plaquette 4 (doubleIndex n)) (hn : ¬∃l∈s,l.val.val∈support p) (h : s → Vector) :
    plaquetteField n p (insertCoordinates s h)=0 := by
  apply (plaquetteField_congr n p (insertCoordinates s h) 0 ?_).trans (map_zero _)
  intro l hl
  have hs : l∉s := fun hs => hn ⟨l,hs,hl⟩
  simp only [insertCoordinates_apply,dite_eq_right hs,Pi.zero_apply]

lemma CurvatureAdmissible.insert (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c v s) (h : s → Vector)
    (p : Plaquette 4 (doubleIndex n)) (hp : plaquetteField n p (insertCoordinates s h)≠0) :
    curvatureSize n c v p≤curvatureRadius := by
  apply hc p
  by_contra hn
  exact hp (plaquetteField_insert_eq_zero n s p hn h)

def frozenLaw (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) : Measure (s → Vector) :=
  (volume.restrict (Metric.ball 0 r)).tilted
    (fun A => -translatedHamiltonian n β c v (freezeCoordinates s b A))

lemma contDiffAt_frozenHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n)
    {r : ℝ} (hr : 0<r) (hrr : 2*r<1) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖≤2*r) (A : s → Vector) (hA : ‖A‖<1) :
    ContDiffAt ℝ 2 (fun X => translatedHamiltonian n β c v (freezeCoordinates s b X)) A := by
  have hn : ‖freezeCoordinates s b A‖<1 := by
    refine (norm_freezeCoordinates_le s b A (le_max_of_le_left (norm_nonneg A))
      (le_max_left _ _) (fun l hl => (hb l hl).trans (le_max_right _ _))).trans_lt ?_
    exact max_lt hA hrr
  exact ((contDiffAt_translatedHamiltonian n β c v (contDiff_translatedAction n c v).contDiffAt
    (fun l => ((norm_le_pi_norm _ l).trans_lt hn).trans (by linarith [Real.two_le_pi]))).of_le (by simp)).comp
    A (contDiff_freezeCoordinates s b).contDiffAt

lemma hessian_frozenHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n)
    {r : ℝ} (hr : 0<r) (hrr : 2*r<1) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖≤2*r) (A : s → Vector) (hA : ‖A‖≤2*r) (h : s → Vector) :
    fderiv ℝ (fderiv ℝ (fun X => translatedHamiltonian n β c v (freezeCoordinates s b X))) A h h=
      iteratedFDeriv ℝ 2 (translatedHamiltonian n β c v) (freezeCoordinates s b A)
        (fun _ => insertCoordinates s h) := by
  have hH : ContDiffOn ℝ 2 (translatedHamiltonian n β c v) (Metric.ball 0 1) := by
    intro X hX
    have hx : ‖X‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using hX
    exact ((contDiffAt_translatedHamiltonian n β c v (contDiff_translatedAction n c v).contDiffAt
      (fun l => ((norm_le_pi_norm X l).trans_lt hx).trans (by linarith [Real.two_le_pi]))).of_le (by simp)).contDiffWithinAt
  change fderiv ℝ (fderiv ℝ (fun X => translatedHamiltonian n β c v
    (insertCoordinates s X+(fun l => if l∈s then 0 else b l)))) A h h=_
  rw [hessian_comp_affine_apply_on_open (translatedHamiltonian n β c v) (insertCoordinates s) _
    Metric.isOpen_ball hH A h h (by
      simpa only [Metric.mem_ball,dist_zero_right,freezeCoordinates] using
        (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans_lt hrr)]
  simp only [iteratedFDeriv_two_apply,freezeCoordinates]

/-- Volume-independent Poincare bound at genuine retained backgrounds. -/
theorem frozenLaw_variance_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s)
    (F G : (s → Vector) → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀A,‖A‖≤2*r→
      (∑i : s × Fin 3,(fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤G A) :
    variance F (frozenLaw n β r c v s b)≤
      (26214400/β)*(∫A,G A ∂frozenLaw n β r c v s b) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := by
    have he := Real.one_le_exp (by norm_num : (0:ℝ)≤4)
    have hh : chartRadius<1 := by unfold chartRadius;apply (div_lt_one (by positivity)).mpr;nlinarith
    exact hrr.trans_lt hh
  have hh := euclideanBlock_variance_le hr hr1
    (fun A => translatedHamiltonian n β c v (freezeCoordinates s b A)) F G
    (contDiffAt_frozenHamiltonian n β c v hr hr1 s b hb) hF hG
    (show 0<β/26214400 by positivity) (by
      intro A hA h
      rw [hessian_frozenHamiltonian n β c v hr hr1 s b hb A hA h]
      have hd := translatedHamiltonian_hessian_coercive n hβ c v
        ((norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr)
        (insertCoordinates s h) (hc.insert n c v s h)
      simpa only [sum_norm_sq_insertCoordinates] using hd) hgrad
  change variance F (frozenLaw n β r c v s b)≤
    (∫A,G A ∂frozenLaw n β r c v s b)/(β/26214400) at hh
  convert! hh using 1 <;> ring

lemma chartRadius_lt_one : chartRadius<1 := by
  have he := Real.one_le_exp (by norm_num : (0:ℝ)≤4)
  unfold chartRadius
  apply (div_lt_one (by positivity)).mpr
  nlinarith

lemma frozenLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrr : 2*r≤chartRadius)
    (c : CoarseConfig n) (v : Field n) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖≤2*r) : IsProbabilityMeasure (frozenLaw n β r c v s b) := by
  apply ball_tilted_probability _ hr
  intro A hA
  have hn : ‖A‖<1 := by
    have hAr : ‖A‖≤r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
    linarith [hrr.trans_lt chartRadius_lt_one]
  exact (contDiffAt_frozenHamiltonian n β c v hr (hrr.trans_lt chartRadius_lt_one) s b hb A hn).continuousAt.continuousWithinAt

def tensorizationConstant : ℝ := (3+2*hessianUpperCoefficient*26214400)^3
lemma tensorizationConstant_pos : 0<tensorizationConstant := by
  have h := hessianUpperCoefficient_pos
  unfold tensorizationConstant
  positivity

/-- Eight-colour tensorization at an arbitrary retained background, with
curvature smallness required only next to the integrated region. -/
theorem frozenLaw_approximate_tensorization (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenLaw n β r c v s b)) :
    variance F (frozenLaw n β r c v s b)≤tensorizationConstant*
      (∑a : Fin 4 × ZMod 2,variance
        (F-MeasureTheory.condExp (frozenColourOutside n s a) (frozenLaw n β r c v s b) F)
        (frozenLaw n β r c v s b)) := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1 := hrr.trans_lt chartRadius_lt_one
  have hh := euclideanBlock_variance_colours_le hr hr1
    (fun A => translatedHamiltonian n β c v (freezeCoordinates s b A))
    (contDiffAt_frozenHamiltonian n β c v hr hr1 s b hb)
    (show 0<β/26214400 by positivity) (show 0≤hessianUpperCoefficient*β by have := hessianUpperCoefficient_pos;positivity)
    (by
      intro A hA h
      rw [hessian_frozenHamiltonian n β c v hr hr1 s b hb A hA h]
      have hd := translatedHamiltonian_hessian_coercive n hβ c v
        ((norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr)
        (insertCoordinates s h) (CurvatureAdmissible.insert n c v s hc h)
      simpa only [sum_norm_sq_insertCoordinates] using hd)
    (by
      intro A hA h
      rw [hessian_frozenHamiltonian n β c v hr hr1 s b hb A hA h]
      have hd := translatedHamiltonian_hessian_upper n hβ c v
        ((norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr) (insertCoordinates s h)
      simpa only [sum_norm_sq_insertCoordinates] using hd)
    3 (κ := Fin 4 × ZMod 2) (by norm_num) (fun l => linkColour l.val.val.val) F hF
  have he : (3+2*(hessianUpperCoefficient*β)/(β/26214400))^3=tensorizationConstant := by
    unfold tensorizationConstant
    field_simp [hβ0.ne']
  dsimp only at hh
  rw [he] at hh
  have hm (a : Fin 4 × ZMod 2) := comap_subtype_restrict_congr (E := Vector)
    (fun l : s => l∉Finset.univ.filter (fun l : s => linkColour l.val.val.val=a))
    (fun l : s => linkColour l.val.val.val≠a) (fun _ => by simp)
  simp_rw [hm] at hh
  exact hh

def heatBathRate : ℝ := 1/(8*tensorizationConstant)
lemma heatBathRate_pos : 0<heatBathRate := by have := tensorizationConstant_pos;unfold heatBathRate;positivity

def frozenHeatBath (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (F : (s → Vector) → ℝ) : (s → Vector) → ℝ :=
  Mettapedia.ProbabilityTheory.ConditionalMoments.averageCondExp
    (μ := frozenLaw n β r c v s b) (frozenColourOutside n s) F

theorem variance_frozenHeatBath_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenLaw n β r c v s b)) :
    variance (frozenHeatBath n β r c v s b F) (frozenLaw n β r c v s b)≤
      Real.exp (-heatBathRate)*variance F (frozenLaw n β r c v s b) := by
  have := frozenLaw_probability n β hr hrr c v s b hb
  have h := Mettapedia.ProbabilityTheory.ConditionalMoments.variance_averageCondExp_le_exp
    (frozenColourOutside n s) (frozenColourOutside_le n s) F hF tensorizationConstant_pos
    (frozenLaw_approximate_tensorization n hβ hr hrr c v s b hb hc F hF)
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  simpa only [frozenHeatBath,heatBathRate,neg_div] using h

lemma frozenLaw_ae_ball (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) :
    ∀ᵐA ∂frozenLaw n β r c v s b,‖A‖<r := by
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with A hA
  simpa only [Metric.mem_ball,dist_zero_right] using hA

lemma frozenLaw_memLp {E : Type*} [NormedAddCommGroup E] (n : ℕ) (β : ℝ)
    {r : ℝ} (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (F : (s → Vector) → E) (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp F p (frozenLaw n β r c v s b) := by
  have := frozenLaw_probability n β hr hrr c v s b hb
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:s→Vector) r).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [frozenLaw_ae_ball n β r c v s b] with A hA
  exact hC A (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA.le)

theorem frozenLaw_variance_linear_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s) (L : (s → Vector) →L[ℝ] ℝ) :
    variance L (frozenLaw n β r c v s b)≤(26214400/β)*‖L‖^2 := by
  have := frozenLaw_probability n β hr hrr c v s b hb
  have hh := frozenLaw_variance_le n hβ hr hrr c v s b hb hc L (fun _ => ‖L‖^2)
    L.contDiff contDiff_const (by
      intro A _
      rw [ContinuousLinearMap.fderiv]
      exact sum_blockBasis_sq_le_opNorm_sq L)
  simpa using hh

theorem frozenLaw_coordinate_variance_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s) (l : s) (j : Fin 3) :
    variance (fun A : s → Vector => A l j) (frozenLaw n β r c v s b)≤26214400/β := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have h := frozenLaw_variance_linear_le n hβ hr hrr c v s b hb hc (blockCoordinate l j)
  have hn := norm_blockCoordinate_le l j
  have hs : ‖blockCoordinate l j‖^2≤1 := by nlinarith [norm_nonneg (blockCoordinate l j)]
  exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (by positivity : 0≤26214400/β))

/-- The thermal variance bound retains the actual shifted mean. -/
theorem frozenLaw_link_secondMoment_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s) (l : s) :
    β*(∫A : s → Vector,‖A l‖^2 ∂frozenLaw n β r c v s b)≤
      78643200+β*‖∫A : s → Vector,A l ∂frozenLaw n β r c v s b‖^2 := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have := frozenLaw_probability n β hr hrr c v s b hb
  have hi : Integrable (fun A : s → Vector => A l) (frozenLaw n β r c v s b) :=
    (frozenLaw_memLp n β hr hrr c v s b hb _ (by fun_prop) 1).integrable le_rfl
  have hi2 (j : Fin 3) : MemLp (fun A : s → Vector => A l j) 2 (frozenLaw n β r c v s b) :=
    frozenLaw_memLp n β hr hrr c v s b hb _ (blockCoordinate l j).continuous 2
  have h := Mettapedia.ProbabilityTheory.ConditionalMoments.scaled_integral_norm_sq_le_of_coordinate_variance
    (fun A : s → Vector => A l) hi hi2 β 26214400 (fun j => by
      have hh := frozenLaw_coordinate_variance_le n hβ hr hrr c v s b hb hc l j
      simpa only [mul_comm] using (le_div_iff₀ hβ0).mp hh)
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at h
  exact h


/-- The actual group density in coordinates relative to a fixed reference. -/
def groupWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) : C(Field n,ℝ) :=
  (reducedWeight n β c).comp ⟨fun v => v*u,continuous_id.mul continuous_const⟩
lemma groupWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u v : Field n) :
    0<groupWeight n β c u v := by
  change 0<reducedWeight n β c (v*u)
  exact reducedWeight_pos n β c (v*u)


/-! ## Exact relative-coordinate laws and shared replicas -/
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Original retained-background conditional law in relative group coordinates. -/
def groupLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) : Measure (Field n) :=
  normalizedLaw volume (groupWeight n β c u)
instance groupLaw_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) :
    IsProbabilityMeasure (groupLaw n β c u) :=
  isProbabilityMeasure_normalizedLaw volume _ (groupWeight_pos n β c u)

def relativeCoordinates (n : ℕ) (u : Field n) (f : Fluctuation n) : Field n :=
  rootedCoordinates n f*u⁻¹
lemma continuous_relativeCoordinates (n : ℕ) (u : Field n) : Continuous (relativeCoordinates n u) :=
  (continuous_rootedCoordinates n).mul continuous_const

lemma measurePreserving_relativeCoordinates (n : ℕ) (u : Field n) :
    MeasurePreserving (relativeCoordinates n u) (volume : Measure (Fluctuation n)) (volume : Measure (Field n)) :=
  (measurePreserving_mul_right volume u⁻¹).comp (measurePreserving_rootedCoordinates n)

lemma groupWeight_relativeCoordinates (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (f : Fluctuation n) :
    groupWeight n β c u (relativeCoordinates n u f)=fineDensity n β (chart n (c,f)) := by
  change reducedWeight n β c ((rootedCoordinates n f*u⁻¹)*u)=_
  rw [inv_mul_cancel_right]
  exact reducedWeight_rootedCoordinates n β c f

/-- Relative translation preserves the exact conditional partition and all
measurable events, with no small-field or curvature hypothesis. -/
theorem measurePreserving_relative_conditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) :
    MeasurePreserving (relativeCoordinates n u) (conditionalLaw n β c) (groupLaw n β c u) := by
  have h := measurePreserving_tilted_measurable (measurePreserving_relativeCoordinates n u)
    (fun v => Real.log (groupWeight n β c u v)) (groupWeight n β c u).continuous.measurable.log
  have he : (fun v => Real.log (groupWeight n β c u v)) ∘ relativeCoordinates n u=
      (fun f => logFiberDensity n β (c,f)) := by
    funext f
    simp only [Function.comp_apply,groupWeight_relativeCoordinates,logFiberDensity]
  rw [he,←conditionalLaw_eq_tilted_logFiberDensity] at h
  rw [groupLaw,normalizedLaw_eq_tilted_log _ _ (groupWeight_pos n β c u)]
  exact h

/-- Both fluctuations are reduced at the same fixed background. -/
theorem measurePreserving_relative_replica_fiber (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) :
    MeasurePreserving (fun p : Fluctuation n × Fluctuation n =>
      (relativeCoordinates n u p.1,relativeCoordinates n u p.2))
      ((conditionalLaw n β c).prod (conditionalLaw n β c))
      ((groupLaw n β c u).prod (groupLaw n β c u)) :=
  (measurePreserving_relative_conditionalLaw n β c u).prod
    (measurePreserving_relative_conditionalLaw n β c u)


lemma continuous_referenceField (n : ℕ) : Continuous (referenceField n) := by
  apply continuous_pi
  intro l
  unfold referenceField referenceLift
  split_ifs <;> fun_prop

/-- Actual logarithmic Wilson density in relative rooted coordinates. -/
def logGroupDensity (n : ℕ) (β : ℝ) (p : CoarseConfig n × Field n) : ℝ :=
  Real.log (groupWeight n β p.1 (referenceField n p.1) p.2)

lemma continuous_logGroupDensity (n : ℕ) (β : ℝ) : Continuous (logGroupDensity n β) := by
  have hp : ∀p : CoarseConfig n × Field n,0<groupWeight n β p.1 (referenceField n p.1) p.2 :=
    fun p => groupWeight_pos n β p.1 (referenceField n p.1) p.2
  apply Continuous.log _ (fun p => (hp p).ne')
  change Continuous (fun p : CoarseConfig n × Field n =>
    fineDensity n β (sectionField n p.1 (p.2*referenceField n p.1)))
  apply (fineDensity n β).continuous.comp
  change Continuous (fun p : CoarseConfig n × Field n =>
    chart n (p.1,rawJoin n ((1,1),p.2*referenceField n p.1)))
  exact (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
    (continuous_fst.prodMk ((continuous_rawJoin n).comp
      (continuous_const.prodMk (continuous_snd.mul ((continuous_referenceField n).comp continuous_fst)))))

lemma measurable_relativeCoordinates_background (n : ℕ) :
    Measurable (fun p : CoarseConfig n × Fluctuation n => relativeCoordinates n (referenceField n p.1) p.2) :=
  (((continuous_rootedCoordinates n).comp continuous_snd).mul
    (((continuous_referenceField n).comp continuous_fst).inv)).measurable

def groupReplicaLaw (n : ℕ) (β : ℝ) : Measure (CoarseConfig n × (Field n × Field n)) :=
  sharedReplicaLaw volume volume (logGroupDensity n β)
instance groupReplicaLaw_probability (n : ℕ) (β : ℝ) : IsProbabilityMeasure (groupReplicaLaw n β) :=
  isProbabilityMeasure_sharedReplicaLaw volume volume _ (continuous_logGroupDensity n β)

def relativeReplicaCoordinates (n : ℕ) (p : CoarseConfig n × (Fluctuation n × Fluctuation n)) :
    CoarseConfig n × (Field n × Field n) :=
  (p.1,(relativeCoordinates n (referenceField n p.1) p.2.1,
    relativeCoordinates n (referenceField n p.1) p.2.2))

/-- The retained field keeps its actual generated distribution. -/
theorem measurePreserving_relative_replicaLaw (n : ℕ) (β : ℝ) :
    MeasurePreserving (relativeReplicaCoordinates n) (replicaLaw n β) (groupReplicaLaw n β) := by
  have h:=measurePreserving_sharedReplica_fiber_map
    (volume : Measure (CoarseConfig n)) (volume : Measure (Fluctuation n)) (volume : Measure (Field n))
    (fun c => relativeCoordinates n (referenceField n c)) (measurable_relativeCoordinates_background n)
    (fun c => measurePreserving_relativeCoordinates n (referenceField n c))
    (logGroupDensity n β) (continuous_logGroupDensity n β)
  have he : (fun p : CoarseConfig n × Fluctuation n =>
      logGroupDensity n β (p.1,relativeCoordinates n (referenceField n p.1) p.2))=logFiberDensity n β := by
    funext p
    simp only [logGroupDensity,groupWeight_relativeCoordinates,logFiberDensity]
  rw [he] at h
  exact h

open scoped ENNReal

lemma integral_groupWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) :
    (∫v,groupWeight n β c u v)=coarseDensity n β c := by
  have hm:=measurePreserving_relativeCoordinates n u
  have h:=integral_map (μ:=(volume : Measure (Fluctuation n))) hm.measurable.aemeasurable
    (groupWeight n β c u).continuous.measurable.aestronglyMeasurable
  rw [hm.map_eq] at h
  rw [h]
  simp_rw [groupWeight_relativeCoordinates]
  rfl

lemma fiberLogPartition_logGroupDensity (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    fiberLogPartition volume (logGroupDensity n β) c=Real.log (coarseDensity n β c) := by
  unfold fiberLogPartition logGroupDensity
  simp_rw [Real.exp_log (groupWeight_pos n β c _ _)]
  rw [integral_groupWeight]

lemma integral_logGroupDensity (n : ℕ) (β : ℝ) :
    (∫p,Real.exp (logGroupDensity n β p) ∂volume.prod volume)=∫U,fineDensity n β U := by
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ (continuous_logGroupDensity n β).rexp)]
  simp only [logGroupDensity,Real.exp_log (groupWeight_pos n β _ _ _),integral_groupWeight]
  exact partition_preserved n β

/-- Relative rooted coordinates preserve both exact normalizers of the
shared-background replica density. -/
theorem groupReplicaLaw_eq (n : ℕ) (β : ℝ) :
    groupReplicaLaw n β=(volume.prod (volume.prod volume)).withDensity (fun p => ENNReal.ofReal
      (groupWeight n β p.1 (referenceField n p.1) p.2.1*groupWeight n β p.1 (referenceField n p.1) p.2.2/
        (coarseDensity n β p.1*(∫U,fineDensity n β U)))) := by
  rw [groupReplicaLaw,sharedReplicaLaw_eq_withDensity volume volume _ (continuous_logGroupDensity n β)]
  congr 1
  funext p
  rw [integral_logGroupDensity]
  simp only [logGroupDensity,Real.exp_log (groupWeight_pos n β _ _ _),integral_groupWeight]

lemma groupLaw_eq_tilted_logGroupDensity (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    groupLaw n β c (referenceField n c)=volume.tilted (fun v => logGroupDensity n β (c,v)) :=
  normalizedLaw_eq_tilted_log _ _ (groupWeight_pos n β c _)

lemma coarseLaw_eq_groupMarginal (n : ℕ) (β : ℝ) :
    coarseLaw n β=fiberMarginal volume volume (logGroupDensity n β) := by
  rw [coarseLaw,normalizedLaw_eq_tilted_log volume (coarseDensity n β) (coarseDensity_pos n β)]
  unfold fiberMarginal
  congr 1
  funext c
  exact (fiberLogPartition_logGroupDensity n β c).symm

lemma integral_groupReplicaLaw (n : ℕ) (β : ℝ)
    (F : CoarseConfig n × (Field n × Field n) → ℝ) (hF : Measurable F)
    (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F p ∂groupReplicaLaw n β)=
      ∫c,∫p,F (c,p) ∂(groupLaw n β c (referenceField n c)).prod (groupLaw n β c (referenceField n c))
        ∂coarseLaw n β := by
  rw [groupReplicaLaw,integral_sharedReplicaLaw_bounded volume volume _ (continuous_logGroupDensity n β) F hF C hFC]
  simp_rw [←groupLaw_eq_tilted_logGroupDensity]
  rw [←coarseLaw_eq_groupMarginal]


def frozenGroupWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : Field n) : C(s → SU2,ℝ) :=
  ⟨fun u => reducedWeight n β c (Function.updateFinset b s u*v),
    (reducedWeight n β c).continuous.comp ((WilsonPinnedIntegral.continuous_updateFinset b s).mul continuous_const)⟩
lemma frozenGroupWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : Field n) (u : s → SU2) :
    0<frozenGroupWeight n β c v s b u := reducedWeight_pos n β c _

/-- The translated frozen law is the exact normalized conditional Haar law. -/
theorem measurePreserving_frozenLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖<Real.pi) :
    MeasurePreserving (fun A : s → Vector => fun l => expChart (A l))
      (frozenLaw n β r c v s b)
      (normalizedLaw (Measure.pi (fun _ : s => smallHaar r))
        (frozenGroupWeight n β c v s (expField n b))) := by
  have := smallHaar_probability hr hrπ
  have hm := measurePreserving_pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : s => smallHaar r) (fun _ => measurePreserving_smallHaar hrπ)
  let W := frozenGroupWeight n β c v s (expField n b)
  have hw := frozenGroupWeight_pos n β c v s (expField n b)
  have h := measurePreserving_tilted_measurable hm (fun u => Real.log (W u)) W.continuous.measurable.log
  rw [pi_cond_logHaar_ball_eq hr hrπ] at h
  have hj : Continuous (productJacobian (ι := s)) := by unfold productJacobian;fun_prop
  have hp : ∀ᵐA ∂volume.restrict (Metric.ball (0:s→Vector) r),0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro l hl
    have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
  have hi : Integrable (fun A : s → Vector => Real.exp (Real.log (productJacobian A)))
      (volume.restrict (Metric.ball 0 r)) :=
    ((hj.continuousOn.integrableOn_compact (isCompact_closedBall (0:s→Vector) r)).mono_set
      Metric.ball_subset_closedBall).congr (hp.mono (fun A hA => (Real.exp_log hA).symm))
  rw [tilted_tilted hi] at h
  have he : (volume.restrict (Metric.ball (0:s→Vector) r)).tilted
      ((fun A => Real.log (productJacobian A))+(fun u => Real.log (W u)) ∘ (fun A l => expChart (A l)))=
      frozenLaw n β r c v s b := by
    rw [frozenLaw,←tilted_add_const _ (fun A => -translatedHamiltonian n β c v (freezeCoordinates s b A))
      (-(∑l : {l : CoTreeLink n // l∉s},Real.log (haarJacobian (b l))))]
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : ∀l : s,‖A l‖<Real.pi := by
      intro l
      have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
    have hW : W (fun l => expChart (A l))=Real.exp (-β*translatedAction n c v (freezeCoordinates s b A)) := by
      change reducedWeight n β c (Function.updateFinset (expField n b) s (fun l => expChart (A l))*v)=_
      rw [←expField_freeze]
      exact reducedWeight_eq_exp_action n β c _
    simp only [Pi.add_apply,Function.comp_apply,hW,Real.log_exp,translatedHamiltonian,
      log_productJacobian_freeze s b hb A ha]
    ring
  rw [he] at h
  rw [normalizedLaw_eq_tilted_log _ _ hw]
  exact h

lemma curvatureAdmissible_referenceField_of_flat (n : ℕ) (c : CoarseConfig n)
    (hc : ∀p : Plaquette 4 n,holonomy (fun i => c (linkAt p i))=1)
    (s : Finset (CoTreeLink n)) : CurvatureAdmissible n c (referenceField n c) s := by
  intro p _
  have hh : holonomy (backgroundPlaquette n c (referenceField n c) p)=1 := by
    change holonomy (fun i => sectionField n c (referenceField n c) (linkAt p i))=1
    simp_rw [sectionField_referenceField]
    rw [holonomy_referenceLift]
    split_ifs
    · exact hc _
    · rfl
  rw [curvatureSize,hh,inv_one,quaternion_one,sub_self,norm_zero]
  exact curvatureRadius_pos.le

/-- Constant commuting link backgrounds are admissible, with no small-link hypothesis. -/
lemma curvatureAdmissible_constant (n : ℕ) (g : SU2) (s : Finset (CoTreeLink n)) :
    CurvatureAdmissible n (fun _ => g) (referenceField n (fun _ => g)) s := by
  apply curvatureAdmissible_referenceField_of_flat
  intro p
  simp [holonomy,mul_assoc]


def plaquetteAction (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) (A : LogField n) : ℝ :=
  plaquette (backgroundPlaquette n c v p) (plaquetteField n p A)

lemma contDiff_plaquetteAction (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) : ContDiff ℝ ω (plaquetteAction n c v p) :=
  (contDiff_plaquette _).comp (plaquetteField n p).contDiff

lemma plaquetteAction_eq (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) (A : LogField n) :
    plaquetteAction n c v p A=SU2WilsonBlockIntegration.potential
      (holonomy (fun i => translatedConfig n c v A (linkAt p i))) := by
  rw [plaquetteAction,plaquette_eq]
  simp only [translatedConfig_eq,plaquetteField_apply,backgroundPlaquette]

theorem plaquetteAction_colour_increment (n : ℕ) (c : CoarseConfig n) (v : Field n) (p : Plaquette 4 (doubleIndex n))
    (s : Finset (CoTreeLink n)) (b : LogField n) (a : Fin 4 × ZMod 2)
    (hcolour : ∀l∈s,linkColour l.val.val=a) (A : s → Vector) :
    plaquetteAction n c v p (freezeCoordinates s b A)-plaquetteAction n c v p (freezeCoordinates s b 0)=
      ∑j : s,(plaquetteAction n c v p (freezeCoordinates s b (Pi.single j (A j)))-
        plaquetteAction n c v p (freezeCoordinates s b 0)) := by
  let F : (s → Vector) → ℝ := fun A => plaquetteAction n c v p (freezeCoordinates s b A)
  have hlocal (X Y : s → Vector)
      (he : ∀l : s,l.val.val.val∈support p→X l=Y l) : F X=F Y := by
    apply congrArg (plaquette (backgroundPlaquette n c v p))
    apply plaquetteField_congr
    intro l hl
    by_cases hs : l∈s
    · simpa only [freezeCoordinates_apply,dite_eq_left hs] using he ⟨l,hs⟩ hl
    · simp only [freezeCoordinates_apply,dite_eq_right hs]
  by_cases hp : ∃l : s,l.val.val.val∈support p
  · obtain ⟨i,hi⟩ := hp
    apply sum_single_increment_of_coordinate F i
    intro X Y hXY
    apply hlocal X Y
    intro l hl
    have he : l=i := Subtype.ext (coTree_eq_of_colour_eq_of_mem_support n p hl hi
      ((hcolour l.val l.property).trans (hcolour i.val i.property).symm))
    simpa only [he] using hXY
  · have he (X : s → Vector) : F X=F 0 := hlocal X 0 (fun l hl => (hp ⟨l,hl⟩).elim)
    change F A-F 0=∑j,(F (Pi.single j (A j))-F 0)
    simp only [he,sub_self,Finset.sum_const_zero]

theorem translatedHamiltonian_colour_increment (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (a : Fin 4 × ZMod 2)
    (hcolour : ∀l∈s,linkColour l.val.val=a) {r : ℝ} (hr : 0≤r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖≤r) (A : s → Vector) (hA : ‖A‖≤r) :
    translatedHamiltonian n β c v (freezeCoordinates s b A)-translatedHamiltonian n β c v (freezeCoordinates s b 0)=
      ∑j : s,(translatedHamiltonian n β c v (freezeCoordinates s b (Pi.single j (A j)))-
        translatedHamiltonian n β c v (freezeCoordinates s b 0)) := by
  have hzero : ‖(0 : s → Vector)‖≤r := by simpa using hr
  have hs (j : s) : ‖(Pi.single j (A j) : s → Vector)‖≤r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    by_cases hi : i=j
    · subst i
      simpa using (norm_le_pi_norm A j).trans hA
    · simp [hi,hr]
  have hchart (X : s → Vector) (hX : ‖X‖≤r) (l : CoTreeLink n) :
      ‖freezeCoordinates s b X l‖<Real.pi :=
    ((norm_le_pi_norm _ l).trans (norm_freezeCoordinates_le s b X hr hX hb)).trans_lt hrπ
  let DP (X : s → Vector) (p : Plaquette 4 (doubleIndex n)) :=
    plaquetteAction n c v p (freezeCoordinates s b X)-plaquetteAction n c v p (freezeCoordinates s b 0)
  let DJ (X : s → Vector) (l : CoTreeLink n) :=
    haarPotential (freezeCoordinates s b X l)-haarPotential (freezeCoordinates s b 0 l)
  have hinc (X : s → Vector) (hX : ‖X‖≤r) :
      translatedHamiltonian n β c v (freezeCoordinates s b X)-translatedHamiltonian n β c v (freezeCoordinates s b 0)=
        β*(∑p,DP X p)+∑l,DJ X l := by
    rw [translatedHamiltonian_eq_sum n β c v (hchart X hX),translatedHamiltonian_eq_sum n β c v (hchart 0 hzero)]
    simp only [translatedAction_eq_sum,DP,DJ,plaquetteAction,Finset.sum_sub_distrib]
    ring
  have hp (p : Plaquette 4 (doubleIndex n)) : DP A p=∑j : s,DP (Pi.single j (A j)) p :=
    plaquetteAction_colour_increment n c v p s b a hcolour A
  have hj (l : CoTreeLink n) : DJ A l=∑j : s,DJ (Pi.single j (A j)) l :=
    haarPotential_coordinate_increment n s b l A
  rw [hinc A hA]
  simp_rw [hinc _ (hs _)]
  simp_rw [hp,hj]
  rw [Finset.sum_comm (f := fun p j => DP (Pi.single j (A j)) p),
    Finset.sum_comm (f := fun l j => DJ (Pi.single j (A j)) l)]
  rw [Finset.mul_sum,Finset.sum_add_distrib]

lemma frozenHamiltonian_increment_local_of_chart (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (s : Finset (CoTreeLink n))
    (b b' : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖<Real.pi) (hb' : ∀l∉s,‖b' l‖<Real.pi)
    (hnear : ∀l∈s,∀k : CoTreeLink n,k∉s→dist l.val.val k.val.val≤1→b k=b' k)
    (A : s → Vector) (hA : ‖A‖≤r) :
    translatedHamiltonian n β c v (freezeCoordinates s b A)-translatedHamiltonian n β c v (freezeCoordinates s b 0)=
      translatedHamiltonian n β c v (freezeCoordinates s b' A)-translatedHamiltonian n β c v (freezeCoordinates s b' 0) := by
  have hd (v : LogField n) (hv : ∀l∉s,‖v l‖<Real.pi) (X : s → Vector) (hX : ‖X‖≤r) (l : CoTreeLink n) :
      ‖freezeCoordinates s v X l‖<Real.pi := by
    by_cases hl : l∈s
    · simp only [freezeCoordinates_apply,dite_eq_left hl]
      exact ((norm_le_pi_norm X ⟨l,hl⟩).trans hX).trans_lt hrπ
    · simpa only [freezeCoordinates_apply,dite_eq_right hl] using hv l hl
  have hz : ‖(0 : s → Vector)‖≤r := by simpa using hr.le
  rw [translatedHamiltonian_eq_sum n β c v (hd b hb A hA),translatedHamiltonian_eq_sum n β c v (hd b hb 0 hz),
    translatedHamiltonian_eq_sum n β c v (hd b' hb' A hA),translatedHamiltonian_eq_sum n β c v (hd b' hb' 0 hz)]
  have hact : translatedAction n c v (freezeCoordinates s b A)-translatedAction n c v (freezeCoordinates s b 0)=
      translatedAction n c v (freezeCoordinates s b' A)-translatedAction n c v (freezeCoordinates s b' 0) := by
    simp only [translatedAction_eq_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : ∃l∈s,l.val.val∈support p
    · obtain ⟨l,hl,hlp⟩ := hp
      have he (X : s → Vector) : plaquetteField n p (freezeCoordinates s b X)=
          plaquetteField n p (freezeCoordinates s b' X) := by
        apply plaquetteField_congr
        intro k hkp
        by_cases hk : k∈s
        · simp only [freezeCoordinates_apply,dite_eq_left hk]
        · simp only [freezeCoordinates_apply,dite_eq_right hk]
          exact hnear l hl k hk (dist_coTree_le_of_common_plaquette n p l k hlp hkp)
      rw [he A,he 0]
    · have he (v : LogField n) : plaquetteField n p (freezeCoordinates s v A)=
          plaquetteField n p (freezeCoordinates s v 0) := by
        apply plaquetteField_congr
        intro l hlp
        have hl : l∉s := fun hl => hp ⟨l,hl,hlp⟩
        simp only [freezeCoordinates_apply,dite_eq_right hl]
      rw [he b,he b',sub_self,sub_self]
  have hhaar : (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b A l))-
      (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b 0 l))=
      (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b' A l))-
      (∑l : CoTreeLink n,haarPotential (freezeCoordinates s b' 0 l)) := by
    rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l∈s
    · simp only [freezeCoordinates_apply,dite_eq_left hl]
    · simp only [freezeCoordinates_apply,dite_eq_right hl,sub_self]
  have hactβ := congrArg (fun x : ℝ => β*x) hact
  simp only [mul_sub] at hactβ
  linarith

/-- The actual normalized conditional law depends only on the distance-one exterior.
This is exact locality, valid at every coupling, before any spectral-gap estimate. -/
theorem frozenLaw_local_of_chart (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (s : Finset (CoTreeLink n))
    (b b' : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀l∉s,‖b l‖<Real.pi) (hb' : ∀l∉s,‖b' l‖<Real.pi)
    (hnear : ∀l∈s,∀k : CoTreeLink n,k∉s→dist l.val.val k.val.val≤1→b k=b' k) :
    frozenLaw n β r c v s b=frozenLaw n β r c v s b' := by
  apply tilted_neg_eq_of_sub_eq _ _ _ (0 : s → Vector)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with A hA
  exact frozenHamiltonian_increment_local_of_chart n β c v s b b' hr hrπ hb hb' hnear A
    (show ‖A‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hA).le



/-- A smooth local score majorant retains the physical reference curvature. -/
def plaquetteGradientMajorant (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) (A : LogField n) : ℝ :=
  64*SU2WilsonBlockIntegration.potential (holonomy (backgroundPlaquette n c v p))+
    512*Real.exp 8*(∑i : Fin 4,‖plaquetteField n p A i‖^2)

lemma contDiff_plaquetteGradientMajorant (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) : ContDiff ℝ 2 (plaquetteGradientMajorant n c v p) := by
  apply contDiff_const.add
  apply contDiff_const.mul
  apply ContDiff.sum
  intro j _
  exact (contDiff_norm_sq ℝ).comp
    (((ContinuousLinearMap.proj j : PlaquetteVector →L[ℝ] Vector).comp (plaquetteField n p)).contDiff)

lemma norm_frozenPlaquetteAction_fderiv_le (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) (s : Finset (CoTreeLink n)) (b : LogField n) (A : s → Vector) :
    ‖fderiv ℝ (fun A => plaquetteAction n c v p (freezeCoordinates s b A)) A‖≤
      ‖fderiv ℝ (plaquette (backgroundPlaquette n c v p)) (plaquetteField n p (freezeCoordinates s b A))‖ := by
  have ha : HasFDerivAt (freezeCoordinates s b) (insertCoordinates s) A := by
    change HasFDerivAt (fun x => insertCoordinates s x+(fun i => if i∈s then 0 else b i))
      (insertCoordinates s) A
    exact (insertCoordinates (V := Vector) s).hasFDerivAt.add_const _
  have hp := (plaquetteField n p).hasFDerivAt.comp A ha
  have hd := ((contDiff_plaquette (backgroundPlaquette n c v p)).differentiable (by simp)).differentiableAt.hasFDerivAt.comp A hp
  change HasFDerivAt (fun A => plaquetteAction n c v p (freezeCoordinates s b A)) _ A at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  apply ((fderiv ℝ (plaquette (backgroundPlaquette n c v p)) _).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left
    ((norm_plaquetteField_apply_le n p _).trans (norm_insertCoordinates_le s w)) (norm_nonneg _)

lemma frozenPlaquetteAction_gradient_le (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) (s : Finset (CoTreeLink n)) (b : LogField n) (A : s → Vector)
    (hA : ‖freezeCoordinates s b A‖≤1) :
    (∑i : s × Fin 3,
      (fderiv ℝ (fun A => plaquetteAction n c v p (freezeCoordinates s b A)) A
        (blockCoordinates (Pi.single i 1)))^2)≤plaquetteGradientMajorant n c v p (freezeCoordinates s b A) := by
  apply (sum_blockBasis_sq_le_opNorm_sq
    (fderiv ℝ (fun A => plaquetteAction n c v p (freezeCoordinates s b A)) A)).trans
  apply ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_frozenPlaquetteAction_fderiv_le n c v p s b A)).trans
  apply (norm_plaquette_deriv_sq_le _ ((norm_plaquetteField_apply_le n p _).trans hA)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pi_norm_sq_le_sum_sq (plaquetteField n p (freezeCoordinates s b A))) (show 0≤512*Real.exp 8 by positivity))

/-- Conditional means on integrated links, with the original exterior retained. -/
def frozenMeanField (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) : LogField n :=
  freezeCoordinates s b (fun l => ∫A : s → Vector,A l ∂frozenLaw n β r c v s b)

theorem frozenLaw_freeze_secondMoment_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r) (hc : CurvatureAdmissible n c v s) (l : CoTreeLink n) :
    β*(∫ A : s → Vector,‖freezeCoordinates s b A l‖^2 ∂frozenLaw n β r c v s b)≤
      78643200+β*‖frozenMeanField n β r c v s b l‖^2 := by
  have := frozenLaw_probability n β hr hrr c v s b hb
  by_cases hl : l∈s
  · simpa only [freezeCoordinates_apply,dite_eq_left hl,frozenMeanField] using
      frozenLaw_link_secondMoment_le n hβ hr hrr c v s b hb hc ⟨l,hl⟩
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_right hl,integral_const,probReal_univ,
      one_smul]
    linarith

theorem frozenLaw_extendField_secondMoment_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r) (hc : CurvatureAdmissible n c v s)
    (l : StrongCouplingCrossing.Link 4 (doubleIndex n)) :
    β*(∫ A : s → Vector,‖extendField n (freezeCoordinates s b A) l‖^2 ∂frozenLaw n β r c v s b)≤
      78643200+β*‖extendField n (frozenMeanField n β r c v s b) l‖^2 := by
  obtain ⟨t,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases t with (j|j)|j
  · simp only [blockIndexEquiv_first,extendField_first,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero,add_zero]
    norm_num
  · simp only [blockIndexEquiv_second,extendField_second,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero,add_zero]
    norm_num
  · rw [blockIndexEquiv_unused]
    by_cases hj : WilsonBlockGauge.IsTree j.val
    · simp only [extendField_unused,dite_eq_left hj,norm_zero,zero_pow (by decide : 2≠0),integral_zero,mul_zero,add_zero]
      norm_num
    · simpa only [extendField_unused,dite_eq_right hj] using
        frozenLaw_freeze_secondMoment_le n hβ hr hrr c v s b hb hc ⟨j,hj⟩

theorem frozenLaw_plaquetteGradientMajorant_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s) (p : Plaquette 4 (doubleIndex n)) :
    β*(∫A : s → Vector,plaquetteGradientMajorant n c v p (freezeCoordinates s b A) ∂frozenLaw n β r c v s b)≤
      (512*Real.exp 8)*314572800+β*plaquetteGradientMajorant n c v p (frozenMeanField n β r c v s b) := by
  have := frozenLaw_probability n β hr hrr c v s b hb
  have hi (j : Fin 4) : Integrable
      (fun A : s → Vector => ‖plaquetteField n p (freezeCoordinates s b A) j‖^2) (frozenLaw n β r c v s b) :=
    (frozenLaw_memLp n β hr hrr c v s b hb _ (by
      exact (continuous_norm.comp ((continuous_apply j).comp
        ((plaquetteField n p).continuous.comp (contDiff_freezeCoordinates s b (k := 2)).continuous))).pow 2) 1).integrable le_rfl
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j∈Finset.univ) =>
    frozenLaw_extendField_secondMoment_le n hβ hr hrr c v s b hb hc (linkAt p j))
  simp only [←plaquetteField_apply] at hs
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum] at hs
  have hi' := integrable_finsetSum Finset.univ (fun j _ => hi j)
  simp only [plaquetteGradientMajorant]
  rw [integral_add (integrable_const _) (hi'.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
  have hc' := mul_le_mul_of_nonneg_left hs (show 0≤512*Real.exp 8 by positivity)
  norm_num only [Nat.cast_ofNat] at hc'
  nlinarith

/-- The variance budget contains the actual reference energy and shifted means. -/
def frozenPlaquetteBudget (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (p : Plaquette 4 (doubleIndex n)) : ℝ :=
  26214400*((512*Real.exp 8)*314572800+
    β*plaquetteGradientMajorant n c v p (frozenMeanField n β r c v s b))

theorem frozenLaw_plaquette_variance_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v s) (p : Plaquette 4 (doubleIndex n)) :
    variance (fun A => β*plaquetteAction n c v p (freezeCoordinates s b A)) (frozenLaw n β r c v s b)≤
      frozenPlaquetteBudget n β r c v s b p := by
  have hβ0 : 0<β := couplingThreshold_pos.trans_le hβ
  have hf := contDiff_freezeCoordinates s b (k := 2)
  have hvar := frozenLaw_variance_le n hβ hr hrr c v s b hb hc
    (fun A => plaquetteAction n c v p (freezeCoordinates s b A))
    (fun A => plaquetteGradientMajorant n c v p (freezeCoordinates s b A))
    (((contDiff_plaquetteAction n c v p).of_le (by simp)).comp hf)
    ((contDiff_plaquetteGradientMajorant n c v p).comp hf)
    (by
      intro A hA
      convert! frozenPlaquetteAction_gradient_le n c v p s b A
        ((norm_freezeCoordinates_le s b A (by positivity : 0≤2*r) hA hb).trans
          (hrr.trans chartRadius_lt_one.le)) using 1)
  rw [variance_const_mul]
  apply (mul_le_mul_of_nonneg_left hvar (sq_nonneg β)).trans
  calc
    _ = 26214400*(β*(∫A : s → Vector,plaquetteGradientMajorant n c v p (freezeCoordinates s b A) ∂frozenLaw n β r c v s b)) := by
      field_simp [hβ0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (frozenLaw_plaquetteGradientMajorant_le n hβ hr hrr c v s b hb hc p) (by norm_num)

/-- Distant large coordinates cancel in the normalized conditional law. -/
theorem frozenLaw_eq_collar (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (hb : ∀k∉s,‖b k‖<Real.pi) :
    frozenLaw n β r c v s b=frozenLaw n β r c v s (collarExterior n s b) := by
  apply frozenLaw_local_of_chart n β c v s b _ hr hrπ hb
  · intro k hk
    unfold collarExterior
    split_ifs
    · exact hb k hk
    · simpa only [norm_zero] using Real.pi_pos
  · intro l hl k hk hdist
    simp only [collarExterior,ite_eq_left ((mem_interactionCollar n s k).mpr ⟨hk,l,hl,hdist⟩)]

/-- Only the protective collar is required to have small logarithmic coordinates. -/
theorem frozenLaw_approximate_tensorization_of_collar (n : ℕ) {β r : ℝ}
    (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : 2*r≤chartRadius)
    (c : CoarseConfig n) (v : Field n) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀k∉s,‖b k‖<Real.pi) (hcol : ∀k∈interactionCollar n s,‖b k‖≤2*r)
    (hc : CurvatureAdmissible n c v s)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenLaw n β r c v s b)) :
    variance F (frozenLaw n β r c v s b)≤tensorizationConstant*
      (∑a : Fin 4 × ZMod 2,variance
        (F-MeasureTheory.condExp (frozenColourOutside n s a) (frozenLaw n β r c v s b) F)
        (frozenLaw n β r c v s b)) := by
  have hrπ : r<Real.pi := by have h:=chartRadius_lt_one;linarith [Real.two_le_pi]
  rw [frozenLaw_eq_collar n β c v s b hr hrπ hb] at hF ⊢
  exact frozenLaw_approximate_tensorization n hβ hr hrr c v s (collarExterior n s b)
    (fun k _ => collarExterior_norm_le n s b (by positivity) hcol k) hc F hF

/-- The local score budget is monotone in the coordinate norms. -/
lemma plaquetteGradientMajorant_mono (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (p : Plaquette 4 (doubleIndex n)) (A B : LogField n)
    (hAB : ∀l,‖A l‖≤‖B l‖) :
    plaquetteGradientMajorant n c v p A≤plaquetteGradientMajorant n c v p B := by
  unfold plaquetteGradientMajorant
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left ?_ (show 0≤512*Real.exp 8 by positivity)
  apply Finset.sum_le_sum
  intro i hi
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  exact norm_extendField_mono n A B hAB (linkAt p i)

/-- Integrated means agree under collar truncation; exterior norms can only decrease. -/
lemma norm_frozenMeanField_collar_le (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (l : CoTreeLink n) :
    ‖frozenMeanField n β r c v s (collarExterior n s b) l‖≤
      ‖frozenMeanField n β r c v s b l‖ := by
  by_cases hl : l∈s
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_left hl]
    rw [frozenLaw_eq_collar n β c v s b hr hrπ hb]
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_right hl,collarExterior]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (b l)

/-- The collar budget is bounded by the budget using the actual exterior and means. -/
theorem frozenPlaquetteBudget_collar_le (n : ℕ) {β r : ℝ} (hβ : 0≤β)
    (hr : 0<r) (hrπ : r<Real.pi) (c : CoarseConfig n) (v : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (p : Plaquette 4 (doubleIndex n)) :
    frozenPlaquetteBudget n β r c v s (collarExterior n s b) p≤
      frozenPlaquetteBudget n β r c v s b p := by
  unfold frozenPlaquetteBudget
  apply mul_le_mul_of_nonneg_left ?_ (show (0:ℝ)≤26214400 by norm_num)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left ?_ hβ
  exact plaquetteGradientMajorant_mono n c v p _ _
    (norm_frozenMeanField_collar_le n β hr hrπ c v s b hb)


lemma norm_frozenMeanField_le (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrr : 2*r≤chartRadius)
    (c : CoarseConfig n) (v : Field n) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖≤2*r) : ‖frozenMeanField n β r c v s b‖≤2*r := by
  have := frozenLaw_probability n β hr hrr c v s b hb
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤2*r)).mpr
  intro l
  by_cases hl : l∈s
  · simp only [frozenMeanField,freezeCoordinates_apply,dite_eq_left hl]
    have hi := (frozenLaw_memLp n β hr hrr c v s b hb (fun A : s → Vector => A ⟨l,hl⟩) (by fun_prop) 1).integrable le_rfl
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫_ : s → Vector,r ∂frozenLaw n β r c v s b :=
        integral_mono_ae hi.norm (integrable_const _) ((frozenLaw_ae_ball n β r c v s b).mono
          (fun A hA => ((norm_le_pi_norm A ⟨l,hl⟩).trans hA.le)))
      _ = r := by simp
      _ ≤ 2*r := by linarith
  · simpa only [frozenMeanField,freezeCoordinates_apply,dite_eq_right hl] using hb l hl

/-- A fixed thermal amplitude bounds the local score budget, including its means. -/
def thermalPlaquetteBudget (A : ℝ) : ℝ :=
  26214400*((512*Real.exp 8)*314572800+(32+8192*Real.exp 8)*A)
lemma thermalPlaquetteBudget_nonneg {A : ℝ} (hA : 0≤A) : 0≤thermalPlaquetteBudget A := by
  unfold thermalPlaquetteBudget
  positivity


end RelativeBackground


/-! ## The actual twice-rooted Wilson fiber

The two independent co-tree fields give an exact ordered eight-factor
plaquette chart. Incidence, background-curvature corrections and both Haar
Jacobians yield local Hessian bounds with volume-independent constants.
The reference curvature conditions include opposite tiles at changed bridges.
A spatial mixing or averaged reconstruction theorem requires further estimates.
-/

namespace TwoScale
open StrongCouplingCrossing WilsonBlockGauge WilsonMaxwellBlock

abbrev LogPair (n : ℕ) := LogField n × LogField (doubleIndex n)
abbrev PlaquetteVector := Fin 8 → Vector

def wordTangent (i : Fin 8) : PlaquetteVector →L[ℝ] ℍ :=
  imaginaryL.comp (ContinuousLinearMap.proj i)
lemma norm_wordTangent_le (i : Fin 8) : ‖wordTangent i‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simpa only [wordTangent,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    imaginaryL_apply,norm_imaginary,one_mul] using norm_le_pi_norm A i

def wordHolonomy (R : Fin 8 → SU2) : PlaquetteVector → ℍ :=
  orderedExpWord (List.ofFn (fun i => (wordTangent i,R i)))
lemma contDiff_wordHolonomy (R : Fin 8 → SU2) : ContDiff ℝ ω (wordHolonomy R) :=
  contDiff_orderedExpWord _
lemma norm_iteratedFDeriv_wordHolonomy (R : Fin 8 → SU2) (A : PlaquetteVector) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (wordHolonomy R) A‖≤8^k*Real.exp (8*‖A‖) := by
  have h:=norm_iteratedFDeriv_orderedExpWord (List.ofFn (fun i => (wordTangent i,R i)))
    (by intro a ha;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha;exact norm_wordTangent_le i) A k
  simpa only [wordHolonomy,List.length_ofFn,Nat.cast_ofNat] using h

def wordPotential (R : Fin 8 → SU2) (A : PlaquetteVector) : ℝ :=1-realCLM (wordHolonomy R A)
lemma contDiff_wordPotential (R : Fin 8 → SU2) : ContDiff ℝ ω (wordPotential R) :=
  contDiff_const.sub (realCLM.contDiff.comp (contDiff_wordHolonomy R))
lemma norm_iteratedFDeriv_wordPotential (R : Fin 8 → SU2) {k : ℕ} (hk : k≠0) (A : PlaquetteVector) :
    ‖iteratedFDeriv ℝ k (wordPotential R) A‖≤8^k*Real.exp (8*‖A‖) := by
  exact (RelativeBackground.norm_iteratedFDeriv_one_sub_clm realCLM (contDiff_wordHolonomy R) hk A).trans
    ((mul_le_mul norm_realCLM_le (norm_iteratedFDeriv_wordHolonomy R A k)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

lemma wordPotential_hessian_variation (R : Fin 8 → SU2) {A : PlaquetteVector} (hA : ‖A‖≤1) :
    ‖iteratedFDeriv ℝ 2 (wordPotential R) A-iteratedFDeriv ℝ 2 (wordPotential R) 0‖≤
      512*Real.exp 8*‖A‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 (wordPotential R)) :=
    (contDiff_wordPotential R).differentiable_iteratedFDeriv (by decide)
  have hb : ∀B∈Metric.closedBall (0:PlaquetteVector) 1,
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 (wordPotential R)) B‖≤512*Real.exp 8 := by
    intro B hB
    rw [norm_fderiv_iteratedFDeriv]
    refine (norm_iteratedFDeriv_wordPotential R (by decide : 3≠0) B).trans ?_
    have hn : ‖B‖≤1 :=by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
    norm_num only
    gcongr
    linarith
  have h:=Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hd x) hb
    (convex_closedBall (0:PlaquetteVector) 1)
    (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
  simpa only [sub_zero] using h

def fineField (n : ℕ) : LogPair n →L[ℝ] (Link 4 (doubleIndex (doubleIndex n)) → Vector) :=
  (extendField (doubleIndex n)).comp (ContinuousLinearMap.snd ℝ (LogField n) (LogField (doubleIndex n)))

def middleField (n : ℕ) : LogPair n →L[ℝ] (Link 4 (doubleIndex (doubleIndex n)) → Vector) :=
  ContinuousLinearMap.pi (fun l => if parity l.1 l.2=1 then
    ((ContinuousLinearMap.proj (lowerSite l.1,l.2)).comp (extendField n)).comp
      (ContinuousLinearMap.fst ℝ (LogField n) (LogField (doubleIndex n))) else 0)

lemma norm_fineField_le (n : ℕ) (A : LogPair n) (l : Link 4 (doubleIndex (doubleIndex n))) :
    ‖fineField n A l‖≤‖A‖ :=
  (norm_extendField_apply_le (doubleIndex n) A.2 l).trans (norm_snd_le A)
lemma norm_middleField_le (n : ℕ) (A : LogPair n) (l : Link 4 (doubleIndex (doubleIndex n))) :
    ‖middleField n A l‖≤‖A‖ := by
  simp only [middleField,ContinuousLinearMap.pi_apply]
  split_ifs
  · exact (norm_extendField_apply_le n A.1 _).trans (norm_fst_le A)
  · simpa only [zero_apply,norm_zero] using norm_nonneg A

def configuration (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) : FineConfig (doubleIndex n) :=
  twoRelativeSection n c (RelativeBackground.translatedField n v A.1)
    (RelativeBackground.translatedField (doubleIndex n) w A.2)

@[simp] lemma configuration_zero (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) :
    configuration n c v w 0=twoRelativeSection n c v w := by
  have hz (k : ℕ) (u : Field k) : RelativeBackground.translatedField k u 0=u := by
    funext l
    simp only [RelativeBackground.translatedField,Pi.zero_apply,expChart_zero,one_mul]
  simp only [configuration,Prod.fst_zero,Prod.snd_zero,hz]

/-- The two fluctuation backgrounds and twice-retained reference are separate. -/
def linkBackground (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (l : Link 4 (doubleIndex (doubleIndex n))) : Fin 3 → SU2 :=
  ![sectionField (doubleIndex n) 1 w l,referenceLift (sectionField n 1 v) l,
    referenceLift (referenceLift c) l]

lemma configuration_eq (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) (l : Link 4 (doubleIndex (doubleIndex n))) :
    configuration n c v w A l=expChart (fineField n A l)*linkBackground n c v w l 0*
      expChart (middleField n A l)*linkBackground n c v w l 1*linkBackground n c v w l 2 := by
  have hf:=RelativeBackground.translatedConfig_eq (doubleIndex n) 1 w A.2 l
  have hm : referenceLift (sectionField n 1 (RelativeBackground.translatedField n v A.1)) l=
      expChart (middleField n A l)*referenceLift (sectionField n 1 v) l := by
    simp only [referenceLift,middleField,ContinuousLinearMap.pi_apply]
    split_ifs
    · exact RelativeBackground.translatedConfig_eq n 1 v A.1 _
    · simp [expChart_zero]
  simp only [configuration,twoRelativeSection_eq_ordered,Pi.mul_apply,hm]
  change sectionField (doubleIndex n) 1 (RelativeBackground.translatedField (doubleIndex n) w A.2) l * _ * _ = _
  rw [show sectionField (doubleIndex n) 1 (RelativeBackground.translatedField (doubleIndex n) w A.2) l=
    expChart (fineField n A l)*linkBackground n c v w l 0 from hf]
  simp [linkBackground,mul_assoc]

def plaquetteField (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    LogPair n →L[ℝ] PlaquetteVector :=
  ContinuousLinearMap.pi ![
    (ContinuousLinearMap.proj (linkAt p 0)).comp (fineField n),
    (ContinuousLinearMap.proj (linkAt p 0)).comp (middleField n),
    (ContinuousLinearMap.proj (linkAt p 1)).comp (fineField n),
    (ContinuousLinearMap.proj (linkAt p 1)).comp (middleField n),
    -((ContinuousLinearMap.proj (linkAt p 2)).comp (middleField n)),
    -((ContinuousLinearMap.proj (linkAt p 2)).comp (fineField n)),
    -((ContinuousLinearMap.proj (linkAt p 3)).comp (middleField n)),
    -((ContinuousLinearMap.proj (linkAt p 3)).comp (fineField n))]

lemma plaquetteField_apply (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (A : LogPair n) :
    plaquetteField n p A=![fineField n A (linkAt p 0),middleField n A (linkAt p 0),
      fineField n A (linkAt p 1),middleField n A (linkAt p 1),
      -middleField n A (linkAt p 2),-fineField n A (linkAt p 2),
      -middleField n A (linkAt p 3),-fineField n A (linkAt p 3)] := by
  funext i
  fin_cases i <;> rfl

lemma norm_plaquetteField_le (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (A : LogPair n) :
    ‖plaquetteField n p A‖≤‖A‖ := by
  rw [plaquetteField_apply]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
  intro i
  fin_cases i
  · exact norm_fineField_le n A (linkAt p 0)
  · exact norm_middleField_le n A (linkAt p 0)
  · exact norm_fineField_le n A (linkAt p 1)
  · exact norm_middleField_le n A (linkAt p 1)
  · change ‖-middleField n A (linkAt p 2)‖≤‖A‖
    simpa only [norm_neg] using norm_middleField_le n A (linkAt p 2)
  · change ‖-fineField n A (linkAt p 2)‖≤‖A‖
    simpa only [norm_neg] using norm_fineField_le n A (linkAt p 2)
  · change ‖-middleField n A (linkAt p 3)‖≤‖A‖
    simpa only [norm_neg] using norm_middleField_le n A (linkAt p 3)
  · change ‖-fineField n A (linkAt p 3)‖≤‖A‖
    simpa only [norm_neg] using norm_fineField_le n A (linkAt p 3)

def wordBackground (R : Fin 4 → Fin 3 → SU2) : Fin 8 → SU2 :=
  ![R 0 0,R 0 1*R 0 2,R 1 0,(R 1 1*R 1 2)*(R 2 1*R 2 2)⁻¹,
    (R 2 0)⁻¹,(R 3 1*R 3 2)⁻¹,(R 3 0)⁻¹,1]

def plaquetteBackground (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) : Fin 8 → SU2 :=
  wordBackground (fun i => linkBackground n c v w (linkAt p i))


lemma sum_fineField_square (n : ℕ) (A : LogPair n) :
    (∑l : Link 4 (doubleIndex (doubleIndex n)),‖fineField n A l‖^2)=
      ∑l : CoTreeLink (doubleIndex n),‖A.2 l‖^2 := by
  exact sum_extendField_square (doubleIndex n) A.2

lemma sum_middleField_square (n : ℕ) (A : LogPair n) :
    (∑l : Link 4 (doubleIndex (doubleIndex n)),‖middleField n A l‖^2)=
      8*∑l : CoTreeLink n,‖A.1 l‖^2 := by
  have ht:=sum_referenceLift (n:=doubleIndex n)
    (fun l => Multiplicative.ofAdd (extendField n A.1 l))
    (fun x : Multiplicative Vector => ‖x.toAdd‖^2) (by simp)
  have he (l : Link 4 (doubleIndex (doubleIndex n))) :
      (referenceLift (fun l => Multiplicative.ofAdd (extendField n A.1 l)) l).toAdd=
        middleField n A l := by
    simp only [referenceLift,middleField,ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  simp only [he,toAdd_ofAdd,sum_extendField_square] at ht
  exact ht

lemma sum_plaquetteField_square_le (n : ℕ) (A : LogPair n) :
    (∑p : Plaquette 4 (doubleIndex (doubleIndex n)),‖plaquetteField n p A‖^2)≤
      512*((∑l : CoTreeLink n,‖A.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖A.2 l‖^2)) := by
  have he (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      (∑i : Fin 8,‖plaquetteField n p A i‖^2)=
        ∑i : Fin 4,(‖fineField n A (linkAt p i)‖^2+‖middleField n A (linkAt p i)‖^2) := by
    simp [plaquetteField,Fin.sum_univ_succ,norm_neg]
    ring
  calc
    _ ≤ ∑p : Plaquette 4 (doubleIndex (doubleIndex n)),∑i : Fin 8,‖plaquetteField n p A i‖^2 :=
      Finset.sum_le_sum (fun p _ => norm_square_le_sum (plaquetteField n p A))
    _ = ∑i : Fin 4,∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
        (‖fineField n A (linkAt p i)‖^2+‖middleField n A (linkAt p i)‖^2) := by
      simp only [he]
      exact Finset.sum_comm
    _ ≤ ∑_i : Fin 4,(16:ℝ)*∑l : Link 4 (doubleIndex (doubleIndex n)),
        (‖fineField n A l‖^2+‖middleField n A l‖^2) :=
      Finset.sum_le_sum (fun i _ => by
        simpa only [Nat.cast_ofNat,show (4:ℝ)*4=16 by norm_num] using sum_linkAt_weight_le
          (d:=4) (n:=doubleIndex (doubleIndex n))
          (fun l => ‖fineField n A l‖^2+‖middleField n A l‖^2)
          (fun l => add_nonneg (sq_nonneg _) (sq_nonneg _)) i)
    _ = 64*((∑l : CoTreeLink (doubleIndex n),‖A.2 l‖^2)+
        8*(∑l : CoTreeLink n,‖A.1 l‖^2)) := by
      rw [Finset.sum_add_distrib,sum_fineField_square,sum_middleField_square]
      simp
      ring
    _ ≤ _ := by
      have h0 : 0≤∑l : CoTreeLink (doubleIndex n),‖A.2 l‖^2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith

lemma wordHolonomy_eq (R : Fin 4 → Fin 3 → SU2) (X Y : Fin 4 → Vector) :
    wordHolonomy (wordBackground R) ![X 0,Y 0,X 1,Y 1,-Y 2,-X 2,-Y 3,-X 3]=
      quaternion (holonomy (fun i => expChart (X i)*R i 0*expChart (Y i)*R i 1*R i 2)) := by
  have hn (q : ℍ) : NormedSpace.exp (-q)=(NormedSpace.exp q)⁻¹ :=
    NormedSpace.exp_neg_of_mem_ball ℝ (by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _)
  have hi (A : Vector) : imaginary (-A)= -imaginary A :=imaginaryL.map_neg A
  simp [wordHolonomy,orderedExpWord,List.ofFn_succ,wordTangent,wordBackground,
    holonomy,quaternion_mul,quaternion_inv,quaternion_expChart,hn,hi,mul_inv_rev,mul_assoc]

lemma wordHolonomy_configuration (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) (A : LogPair n) :
    wordHolonomy (plaquetteBackground n c v w p) (plaquetteField n p A)=
      quaternion (holonomy (fun i => configuration n c v w A (linkAt p i))) := by
  rw [plaquetteField_apply]
  simpa only [plaquetteBackground,configuration_eq] using wordHolonomy_eq
    (fun i => linkBackground n c v w (linkAt p i))
    (fun i => fineField n A (linkAt p i)) (fun i => middleField n A (linkAt p i))

lemma wordPotential_configuration (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) (A : LogPair n) :
    wordPotential (plaquetteBackground n c v w p) (plaquetteField n p A)=
      SU2WilsonBlockIntegration.potential (holonomy (fun i => configuration n c v w A (linkAt p i))) := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  simp only [wordPotential,wordHolonomy_configuration,realCLM_apply]

def action (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) : ℝ :=totalAction (doubleIndex (doubleIndex n)) (configuration n c v w A)
lemma action_eq_sum (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) (A : LogPair n) :
    action n c v w A=∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
      wordPotential (plaquetteBackground n c v w p) (plaquetteField n p A) := by
  simp only [action,totalAction_apply,wordPotential_configuration]
lemma contDiff_action (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) :
    ContDiff ℝ ω (action n c v w) := by
  rw [show action n c v w=(fun A => ∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
    wordPotential (plaquetteBackground n c v w p) (plaquetteField n p A)) from funext (action_eq_sum n c v w)]
  exact ContDiff.sum (fun p _ => (contDiff_wordPotential _).comp (plaquetteField n p).contDiff)

def relativeWordPotential (R : Fin 8 → SU2) (U : SU2) (A : PlaquetteVector) : ℝ :=
  1-realCLM (quaternionRightCLM (quaternion U⁻¹) (wordHolonomy R A))
lemma contDiff_relativeWordPotential (R : Fin 8 → SU2) (U : SU2) :
    ContDiff ℝ ω (relativeWordPotential R U) :=
  contDiff_const.sub (realCLM.contDiff.comp
    ((quaternionRightCLM _).contDiff.comp (contDiff_wordHolonomy R)))

lemma relativeWordPotential_configuration (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) (A : LogPair n) :
    relativeWordPotential (plaquetteBackground n c v w p)
      (holonomy (fun i => configuration n c v w 0 (linkAt p i))) (plaquetteField n p A)=
    SU2WilsonBlockIntegration.potential
      (holonomy (fun i => configuration n c v w A (linkAt p i))*
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))⁻¹) := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  simp only [relativeWordPotential,quaternionRightCLM_apply,wordHolonomy_configuration,
    realCLM_apply,quaternion_mul]

def relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) : ℝ := ∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
    SU2WilsonBlockIntegration.potential
      (holonomy (fun i => configuration n c v w A (linkAt p i))*
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))⁻¹)
lemma relativeAction_eq_sum (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) (A : LogPair n) :
    relativeAction n c v w A=∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
      relativeWordPotential (plaquetteBackground n c v w p)
        (holonomy (fun i => configuration n c v w 0 (linkAt p i))) (plaquetteField n p A) := by
  simp only [relativeAction,relativeWordPotential_configuration]
lemma contDiff_relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) :
    ContDiff ℝ ω (relativeAction n c v w) := by
  rw [show relativeAction n c v w=(fun A => ∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
    relativeWordPotential (plaquetteBackground n c v w p)
      (holonomy (fun i => configuration n c v w 0 (linkAt p i))) (plaquetteField n p A)) from
        funext (relativeAction_eq_sum n c v w)]
  exact ContDiff.sum (fun p _ => (contDiff_relativeWordPotential _ _).comp (plaquetteField n p).contDiff)

lemma relativeAction_nonneg (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) : 0≤relativeAction n c v w A :=
  Finset.sum_nonneg (fun _ _ => (SU2WilsonBlockIntegration.potential_bounds _).1)
@[simp] lemma relativeAction_zero (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) :
    relativeAction n c v w 0=0 := by
  simp only [relativeAction,mul_inv_cancel,SU2WilsonBlockIntegration.Thermal.potential_eq,
    scalar_eq_quaternion_re,quaternion_one]
  simp

lemma coordinateAction_le_relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) (hcurv : ∀p : Plaquette 4 (doubleIndex n),
      configuration n c v w A (blockPlaquetteBridge p)≠configuration n c v w 0 (blockPlaquetteBridge p) →
      length (holonomy (fun i => configuration n c v w 0 (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600) :
    coordinateAction n (expField n A.1)+coordinateAction (doubleIndex n) (expField (doubleIndex n) A.2)≤
      51002985676800*relativeAction n c v w A := by
  have hcurv' := hcurv
  rw [configuration_zero] at hcurv'
  dsimp only [configuration] at hcurv'
  have h:=twoRelative_coordinate_curvature_energy_le n c
    (RelativeBackground.translatedField n v A.1) v
    (RelativeBackground.translatedField (doubleIndex n) w A.2) w hcurv'
  rw [←configuration_zero n c v w] at h
  simp only [RelativeBackground.translatedField,mul_inv_cancel_right,length_sq_potential,
    ←Finset.mul_sum] at h
  change 4*coordinateAction n (expField n A.1)+
    4*coordinateAction (doubleIndex n) (expField (doubleIndex n) A.2)≤
      51002985676800*(4*relativeAction n c v w A) at h
  linarith

open Filter
open scoped Topology
lemma tendsto_relativeAction_div_square (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (h : LogPair n) :
    Tendsto (fun t : ℝ => relativeAction n c v w (t • h)/t^2) (𝓝[≠] 0)
      (𝓝 (iteratedFDeriv ℝ 2 (relativeAction n c v w) 0 (fun _ => h)/2)) := by
  let L : ℝ →L[ℝ] LogPair n :=(ContinuousLinearMap.id ℝ ℝ).smulRight h
  have hf : ContDiff ℝ 2 ((relativeAction n c v w) ∘ L) :=
    ((contDiff_relativeAction n c v w).comp L.contDiff).of_le (by simp)
  have hm : IsLocalMin ((relativeAction n c v w) ∘ L) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [Function.comp_apply,map_zero,relativeAction_zero] using relativeAction_nonneg n c v w (L t)
  have h0 : ((relativeAction n c v w) ∘ L) 0=0 :=by simp
  have hi : iteratedDeriv 2 ((relativeAction n c v w) ∘ L) 0=
      iteratedFDeriv ℝ 2 (relativeAction n c v w) 0 (fun _ => h) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right (contDiff_relativeAction n c v w) 0 (by simp)]
    simp [L]
  have ht:=tendsto_div_square_of_contDiff hf h0 hm.deriv_eq_zero
  rw [hi] at ht
  exact ht

/-- The comparison Hessian uses the actual two-level coordinates and the
Wilson normalization. The actual action also has a curvature correction. -/
theorem relativeAction_hessian_zero_coercive (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (h : LogPair n) (hcurv : ∀t : ℝ,∀p : Plaquette 4 (doubleIndex n),
      configuration n c v w (t • h) (blockPlaquetteBridge p)≠configuration n c v w 0 (blockPlaquetteBridge p) →
      length (holonomy (fun i => configuration n c v w 0 (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600) :
    ((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))/51002985676800≤
      iteratedFDeriv ℝ 2 (relativeAction n c v w) 0 (fun _ => h) := by
  have hh:=(tendsto_relativeAction_div_square n c v w h).const_mul 51002985676800
  have hc:=(SU2WilsonSmallField.tendsto_coordinateAction_div_square n h.1).add
    (SU2WilsonSmallField.tendsto_coordinateAction_div_square (doubleIndex n) h.2)
  have he : ∀ᶠt : ℝ in 𝓝[≠] 0,
      coordinateAction n (expField n (t • h.1))/t^2+
        coordinateAction (doubleIndex n) (expField (doubleIndex n) (t • h.2))/t^2≤
          51002985676800*(relativeAction n c v w (t • h)/t^2) := by
    apply Filter.Eventually.of_forall
    intro t
    have hfst : (t • h).1=t • h.1 :=rfl
    have hsnd : (t • h).2=t • h.2 :=rfl
    simpa only [mul_div_assoc,add_div,hfst,hsnd] using div_le_div_of_nonneg_right
      (coordinateAction_le_relativeAction n c v w (t • h) (hcurv t)) (sq_nonneg t)
  have hle:=le_of_tendsto_of_tendsto hc hh he
  linarith

lemma wordPotential_sub_relative (R : Fin 8 → SU2) (U : SU2) :
    wordPotential R-relativeWordPotential R U=holonomyCurvatureFunctional U ∘ wordHolonomy R := by
  funext A
  simp only [Pi.sub_apply,wordPotential,relativeWordPotential,Function.comp_apply,
    holonomyCurvatureFunctional,ContinuousLinearMap.comp_apply,quaternionRightCLM_apply,mul_sub,mul_one,map_sub]
  ring
lemma iteratedFDeriv_wordCurvature_correction (R : Fin 8 → SU2) (U : SU2) (k : ℕ) (A : PlaquetteVector) :
    iteratedFDeriv ℝ k (wordPotential R) A-iteratedFDeriv ℝ k (relativeWordPotential R U) A=
      (holonomyCurvatureFunctional U).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (wordHolonomy R) A) := by
  rw [←iteratedFDeriv_sub_apply ((contDiff_wordPotential R).of_le (by simp)).contDiffAt
    ((contDiff_relativeWordPotential R U).of_le (by simp)).contDiffAt,wordPotential_sub_relative]
  exact (holonomyCurvatureFunctional U).iteratedFDeriv_comp_left (contDiff_wordHolonomy R).contDiffAt (by simp)
lemma norm_wordCurvature_correction_le (R : Fin 8 → SU2) (U : SU2) (k : ℕ) (A : PlaquetteVector) :
    ‖iteratedFDeriv ℝ k (wordPotential R) A-iteratedFDeriv ℝ k (relativeWordPotential R U) A‖≤
      ‖quaternion U⁻¹-1‖*(8^k*Real.exp (8*‖A‖)) := by
  rw [iteratedFDeriv_wordCurvature_correction]
  exact ((holonomyCurvatureFunctional U).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul (norm_holonomyCurvatureFunctional_le U) (norm_iteratedFDeriv_wordHolonomy R A k)
      (norm_nonneg _) (norm_nonneg _))
theorem iteratedFDeriv_action (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) (A : LogPair n) (k : ℕ) :
    iteratedFDeriv ℝ k (action n c v w) A=
      ∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
        (iteratedFDeriv ℝ k (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p A)).compContinuousLinearMap
          (fun _ => plaquetteField n p) := by
  rw [show action n c v w=(fun B => ∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
    (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p B)) from funext (action_eq_sum n c v w)]
  rw [iteratedFDeriv_fun_sum_apply (f := fun p B => (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p B)) (fun p _ =>
    (((contDiff_wordPotential (plaquetteBackground n c v w p)).comp (plaquetteField n p).contDiff).of_le (by simp)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro p _
  exact (plaquetteField n p).iteratedFDeriv_comp_right (contDiff_wordPotential (plaquetteBackground n c v w p)) A (by simp)

theorem action_hessian_variation (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) {A : LogPair n} (hA : ‖A‖≤1) (h : LogPair n) :
    |iteratedFDeriv ℝ 2 (action n c v w) A (fun _ => h)-
      iteratedFDeriv ℝ 2 (action n c v w) 0 (fun _ => h)|≤
      262144*Real.exp 8*‖A‖*((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2)) := by
  have hp (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      |iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) 0 (fun _ => plaquetteField n p h)|≤
       (512*Real.exp 8*‖A‖)*‖plaquetteField n p h‖^2 := by
    have hn := wordPotential_hessian_variation (plaquetteBackground n c v w p) ((norm_plaquetteField_le n p A).trans hA)
    have hv := (iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p A)-
      iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) 0).le_opNorm (fun _ : Fin 2 => plaquetteField n p h)
    simp only [sub_apply,Real.norm_eq_abs,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] at hv
    refine hv.trans ?_
    gcongr
    exact hn.trans (by gcongr;exact norm_plaquetteField_le n p A)
  rw [iteratedFDeriv_action,iteratedFDeriv_action]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
      |iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p A) (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) 0 (fun _ => plaquetteField n p h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (512*Real.exp 8*‖A‖)*∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),‖plaquetteField n p h‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p _ => hp p)
    _ ≤ (512*Real.exp 8*‖A‖)*(512*((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))) := by
      gcongr
      exact sum_plaquetteField_square_le n h
    _ = _ := by ring

theorem iteratedFDeriv_relativeAction (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) (A : LogPair n) (k : ℕ) :
    iteratedFDeriv ℝ k (relativeAction n c v w) A=
      ∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
        (iteratedFDeriv ℝ k (relativeWordPotential (plaquetteBackground n c v w p)
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))) (plaquetteField n p A)).compContinuousLinearMap
          (fun _ => plaquetteField n p) := by
  rw [show relativeAction n c v w=(fun B => ∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
    (relativeWordPotential (plaquetteBackground n c v w p)
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))) (plaquetteField n p B)) from funext (relativeAction_eq_sum n c v w)]
  rw [iteratedFDeriv_fun_sum_apply (f := fun p B => (relativeWordPotential (plaquetteBackground n c v w p)
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))) (plaquetteField n p B)) (fun p _ =>
    (((contDiff_relativeWordPotential (plaquetteBackground n c v w p)
      (holonomy (fun i => configuration n c v w 0 (linkAt p i)))).comp (plaquetteField n p).contDiff).of_le (by simp)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro p _
  exact (plaquetteField n p).iteratedFDeriv_comp_right (contDiff_relativeWordPotential (plaquetteBackground n c v w p)
      (holonomy (fun i => configuration n c v w 0 (linkAt p i)))) A (by simp)

def curvatureSize (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) : ℝ :=
  ‖quaternion (holonomy (fun i => configuration n c v w 0 (linkAt p i)))⁻¹-1‖

theorem action_hessian_curvature_sum (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) (h : LogPair n) :
    |iteratedFDeriv ℝ 2 (action n c v w) 0 (fun _ => h)-
      iteratedFDeriv ℝ 2 (relativeAction n c v w) 0 (fun _ => h)|≤
      64*∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),curvatureSize n c v w p*‖plaquetteField n p h‖^2 := by
  have hp (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      |iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) 0 (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (relativeWordPotential (plaquetteBackground n c v w p)
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))) 0 (fun _ => plaquetteField n p h)|≤
       (64*curvatureSize n c v w p)*‖plaquetteField n p h‖^2 := by
    have hn := norm_wordCurvature_correction_le (plaquetteBackground n c v w p)
      (holonomy (fun i => configuration n c v w 0 (linkAt p i))) 2 0
    norm_num only [norm_zero,mul_zero,Real.exp_zero,mul_one,pow_succ,pow_zero] at hn
    have hv := (iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) 0-
      iteratedFDeriv ℝ 2 (relativeWordPotential (plaquetteBackground n c v w p)
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))) 0).le_opNorm
      (fun _ : Fin 2 => plaquetteField n p h)
    simp only [sub_apply,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    simpa only [curvatureSize,mul_comm] using hn
  rw [iteratedFDeriv_action,iteratedFDeriv_relativeAction]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
      |iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) 0 (fun _ => plaquetteField n p h)-
       iteratedFDeriv ℝ 2 (relativeWordPotential (plaquetteBackground n c v w p)
        (holonomy (fun i => configuration n c v w 0 (linkAt p i)))) 0 (fun _ => plaquetteField n p h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),(64*curvatureSize n c v w p)*‖plaquetteField n p h‖^2 :=
      Finset.sum_le_sum (fun p _ => hp p)
    _ = _ := by simp only [Finset.mul_sum,mul_assoc]

/-- Only plaquettes touched by the tangent field need a curvature bound. -/
theorem action_hessian_curvature_le (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (h : LogPair n) {δ : ℝ} (hδ : 0≤δ)
    (hc : ∀ p,plaquetteField n p h≠0 → curvatureSize n c v w p≤δ) :
    |iteratedFDeriv ℝ 2 (action n c v w) 0 (fun _ => h)-
      iteratedFDeriv ℝ 2 (relativeAction n c v w) 0 (fun _ => h)|≤
      32768*δ*((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2)) := by
  apply (action_hessian_curvature_sum n c v w h).trans
  calc
    _ ≤ 64*∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),δ*‖plaquetteField n p h‖^2 := by
      apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : plaquetteField n p h=0
      · simp only [hp,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
        exact le_rfl
      · exact mul_le_mul_of_nonneg_right (hc p hp) (sq_nonneg _)
    _ = (64*δ)*∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),‖plaquetteField n p h‖^2 := by
      rw [←Finset.mul_sum,mul_assoc]
    _ ≤ (64*δ)*(512*((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))) :=
      mul_le_mul_of_nonneg_left (sum_plaquetteField_square_le n h) (by positivity)
    _ = _ := by ring

def curvatureRadius : ℝ :=1/(131072*51002985676800)
def chartRadius : ℝ :=1/(1048576*51002985676800*Real.exp 8)
lemma curvatureRadius_pos : 0<curvatureRadius := by norm_num [curvatureRadius]
lemma chartRadius_pos : 0<chartRadius := by unfold chartRadius;positivity
lemma chartRadius_le_one : chartRadius≤1 := by
  have he : 1≤Real.exp 8 :=Real.one_le_exp (by norm_num)
  unfold chartRadius
  exact (div_le_one (by positivity)).mpr (by nlinarith)

/-- Coercivity of the actual twice-rooted Wilson action, retaining the
changed-bridge and touched-plaquette curvature requirements separately. -/
theorem action_hessian_coercive (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (hA : ‖A‖≤chartRadius) (h : LogPair n)
    (hbridge : ∀t : ℝ,∀p : Plaquette 4 (doubleIndex n),
      configuration n c v w (t • h) (blockPlaquetteBridge p)≠configuration n c v w 0 (blockPlaquetteBridge p) →
      length (holonomy (fun i => configuration n c v w 0 (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600)
    (hc : ∀p,plaquetteField n p h≠0 → curvatureSize n c v w p≤curvatureRadius) :
    ((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))/102005971353600≤
      iteratedFDeriv ℝ 2 (action n c v w) A (fun _ => h) := by
  have hz:=relativeAction_hessian_zero_coercive n c v w h hbridge
  have hc':=action_hessian_curvature_le n c v w h curvatureRadius_pos.le hc
  have hv:=action_hessian_variation n c v w (hA.trans chartRadius_le_one) h
  have hr : 262144*Real.exp 8*chartRadius=(1:ℝ)/204011942707200 := by
    unfold chartRadius
    field_simp
    ring
  have hp : 262144*Real.exp 8*‖A‖*((∑l : CoTreeLink n,‖h.1 l‖^2)+
      (∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))≤
      ((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))/204011942707200 := by
    calc
      _ ≤ 262144*Real.exp 8*chartRadius*((∑l : CoTreeLink n,‖h.1 l‖^2)+
          (∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2)) := by gcongr
      _ = _ := by rw [hr];ring
  have hl:=(abs_le.mp (hv.trans hp)).1
  have hcL:=(abs_le.mp hc').1
  norm_num only [curvatureRadius] at hcL
  linarith


lemma action_hessian_upper (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (hA : ‖A‖≤1) (h : LogPair n) :
    |iteratedFDeriv ℝ 2 (action n c v w) A (fun _ => h)|≤
      (32768*Real.exp 8)*((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2)) := by
  have hp (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      |iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p))
        (plaquetteField n p A) (fun _ => plaquetteField n p h)|≤
      (64*Real.exp 8)*‖plaquetteField n p h‖^2 := by
    have hb : ‖iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p))
        (plaquetteField n p A)‖≤64*Real.exp 8 := by
      apply (norm_iteratedFDeriv_wordPotential _ (by decide : 2≠0) _).trans
      norm_num only
      gcongr
      have hN:=(norm_plaquetteField_le n p A).trans hA
      linarith
    have hv:=(iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p))
      (plaquetteField n p A)).le_of_opNorm_le hb (fun _ : Fin 2 => plaquetteField n p h)
    simpa only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hv
  rw [iteratedFDeriv_action]
  simp only [sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc
    _ ≤ ∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
        |iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p))
          (plaquetteField n p A) (fun _ => plaquetteField n p h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (64*Real.exp 8)*∑p : Plaquette 4 (doubleIndex (doubleIndex n)),‖plaquetteField n p h‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p _ => hp p)
    _ ≤ (64*Real.exp 8)*(512*((∑l : CoTreeLink n,‖h.1 l‖^2)+
        (∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))) :=
      mul_le_mul_of_nonneg_left (sum_plaquetteField_square_le n h) (by positivity)
    _ = _ := by ring

/-- Both normalized Haar Jacobians remain in the actual logarithmic density. -/
def hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) : ℝ :=
  β*action n c v w A-Real.log (productJacobian A.1)-Real.log (productJacobian A.2)

lemma exp_neg_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (h1 : ∀l,‖A.1 l‖<Real.pi) (h2 : ∀l,‖A.2 l‖<Real.pi) :
    Real.exp (-hamiltonian n β c v w A)=
      Real.exp (-β*action n c v w A)*productJacobian A.1*productJacobian A.2 := by
  have hm1 : A.1∈logDomain (CoTreeLink n) :=fun l _ => by
    simpa only [Metric.mem_ball,dist_zero_right] using h1 l
  have hm2 : A.2∈logDomain (CoTreeLink (doubleIndex n)) :=fun l _ => by
    simpa only [Metric.mem_ball,dist_zero_right] using h2 l
  have he : -hamiltonian n β c v w A=
      (-β*action n c v w A+Real.log (productJacobian A.1))+Real.log (productJacobian A.2) :=by
    unfold hamiltonian
    ring
  rw [he,Real.exp_add,Real.exp_add,Real.exp_log (productJacobian_pos hm1),Real.exp_log (productJacobian_pos hm2)]

lemma hamiltonian_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (h1 : ∀l,‖A.1 l‖<Real.pi) (h2 : ∀l,‖A.2 l‖<Real.pi) :
    hamiltonian n β c v w A=β*action n c v w A+
      (∑l : CoTreeLink n,haarPotential (A.1 l))+
      (∑l : CoTreeLink (doubleIndex n),haarPotential (A.2 l)) := by
  have hm1 : A.1∈logDomain (CoTreeLink n) :=fun l _ => by
    simpa only [Metric.mem_ball,dist_zero_right] using h1 l
  have hm2 : A.2∈logDomain (CoTreeLink (doubleIndex n)) :=fun l _ => by
    simpa only [Metric.mem_ball,dist_zero_right] using h2 l
  rw [hamiltonian,log_productJacobian hm1,log_productJacobian hm2]
  simp only [haarPotential,Finset.sum_neg_distrib]
  ring

lemma hamiltonian_locally_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (h1 : ∀l,‖A.1 l‖<Real.pi) (h2 : ∀l,‖A.2 l‖<Real.pi) :
    hamiltonian n β c v w =ᶠ[𝓝 A] (fun B => β*action n c v w B+
      (∑l : CoTreeLink n,haarPotential (B.1 l))+
      (∑l : CoTreeLink (doubleIndex n),haarPotential (B.2 l))) := by
  have hleft : ∀l : CoTreeLink n,∀ᶠB : LogPair n in 𝓝 A,‖B.1 l‖<Real.pi := fun l =>
    (isOpen_lt ((continuous_apply l).comp continuous_fst).norm continuous_const).mem_nhds (h1 l)
  have hright : ∀l : CoTreeLink (doubleIndex n),∀ᶠB : LogPair n in 𝓝 A,‖B.2 l‖<Real.pi := fun l =>
    (isOpen_lt ((continuous_apply l).comp continuous_snd).norm continuous_const).mem_nhds (h2 l)
  filter_upwards [Filter.eventually_all.mpr hleft,Filter.eventually_all.mpr hright] with B hB1 hB2
  exact hamiltonian_eq_sum n β c v w hB1 hB2


def middleProj (n : ℕ) (l : CoTreeLink n) : LogPair n →L[ℝ] Vector :=
  (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℝ (LogField n) (LogField (doubleIndex n)))
def fineProj (n : ℕ) (l : CoTreeLink (doubleIndex n)) : LogPair n →L[ℝ] Vector :=
  (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ (LogField n) (LogField (doubleIndex n)))

lemma iteratedFDeriv_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : LogPair n) (k : ℕ) (h1 : ∀l,‖A.1 l‖<Real.pi) (h2 : ∀l,‖A.2 l‖<Real.pi) :
    iteratedFDeriv ℝ k (hamiltonian n β c v w) A=
      β • iteratedFDeriv ℝ k (action n c v w) A+
      (∑l : CoTreeLink n,(iteratedFDeriv ℝ k haarPotential (A.1 l)).compContinuousLinearMap (fun _ => middleProj n l))+
      (∑l : CoTreeLink (doubleIndex n),(iteratedFDeriv ℝ k haarPotential (A.2 l)).compContinuousLinearMap (fun _ => fineProj n l)) := by
  have hleft (l : CoTreeLink n) : ContDiffAt ℝ k (fun B : LogPair n => haarPotential (B.1 l)) A :=
    ((contDiffAt_haarPotential (h1 l)).comp A (middleProj n l).contDiff.contDiffAt).of_le (by simp)
  have hright (l : CoTreeLink (doubleIndex n)) : ContDiffAt ℝ k (fun B : LogPair n => haarPotential (B.2 l)) A :=
    ((contDiffAt_haarPotential (h2 l)).comp A (fineProj n l).contDiff.contDiffAt).of_le (by simp)
  have hc : ContDiffAt ℝ k (fun B : LogPair n => β • action n c v w B) A :=
    ((contDiff_action n c v w).contDiffAt.const_smul β).of_le (by simp)
  have hs1 : ContDiffAt ℝ k (fun B : LogPair n => ∑l : CoTreeLink n,haarPotential (B.1 l)) A :=
    ContDiffAt.sum (fun l _ => hleft l)
  have hs2 : ContDiffAt ℝ k (fun B : LogPair n => ∑l : CoTreeLink (doubleIndex n),haarPotential (B.2 l)) A :=
    ContDiffAt.sum (fun l _ => hright l)
  rw [((hamiltonian_locally_eq_sum n β c v w h1 h2).iteratedFDeriv ℝ k).eq_of_nhds]
  change iteratedFDeriv ℝ k (((fun B : LogPair n => β • action n c v w B)+
    (fun B : LogPair n => ∑l : CoTreeLink n,haarPotential (B.1 l)))+
    (fun B : LogPair n => ∑l : CoTreeLink (doubleIndex n),haarPotential (B.2 l))) A=_
  rw [iteratedFDeriv_add_apply
    (f:=((fun B : LogPair n => β • action n c v w B)+
      (fun B : LogPair n => ∑l : CoTreeLink n,haarPotential (B.1 l))))
    (hc.add hs1) hs2,iteratedFDeriv_add_apply hc hs1,
    iteratedFDeriv_const_smul_apply' (a:=β) ((contDiff_action n c v w).contDiffAt.of_le (by simp)),
    iteratedFDeriv_fun_sum_apply (f:=fun l (B : LogPair n) => haarPotential (B.1 l)) (fun l _ => hleft l),
    iteratedFDeriv_fun_sum_apply (f:=fun l (B : LogPair n) => haarPotential (B.2 l)) (fun l _ => hright l)]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun l _ => iteratedFDeriv_haarPotential_comp (middleProj n l) A k (h1 l))
  · exact Finset.sum_congr rfl (fun l _ => iteratedFDeriv_haarPotential_comp (fineProj n l) A k (h2 l))

/-- The threshold absorbs both exact Haar curvature contributions. -/
def couplingThreshold : ℝ :=13056764333260800*Real.exp 2
lemma couplingThreshold_pos : 0<couplingThreshold := by unfold couplingThreshold;positivity

lemma hamiltonian_hessian_coercive (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (hA : ‖A‖≤chartRadius) (h : LogPair n)
    (hbridge : ∀t : ℝ,∀p : Plaquette 4 (doubleIndex n),
      configuration n c v w (t • h) (blockPlaquetteBridge p)≠configuration n c v w 0 (blockPlaquetteBridge p) →
      length (holonomy (fun i => configuration n c v w 0 (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600)
    (hc : ∀p,plaquetteField n p h≠0 → curvatureSize n c v w p≤curvatureRadius) :
    (β/204011942707200)*((∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2))≤
      iteratedFDeriv ℝ 2 (hamiltonian n β c v w) A (fun _ => h) := by
  have hβ0 : 0<β :=couplingThreshold_pos.trans_le hβ
  have ha:=action_hessian_coercive n c v w hA h hbridge hc
  have hn1 : ‖A.1‖≤1 :=(norm_fst_le A).trans (hA.trans chartRadius_le_one)
  have hn2 : ‖A.2‖≤1 :=(norm_snd_le A).trans (hA.trans chartRadius_le_one)
  have hj1:=haar_hessian_form_bound n hn1 h.1
  have hj2:=haar_hessian_form_bound (doubleIndex n) hn2 h.2
  have hd1 : ∀l,‖A.1 l‖<Real.pi :=fun l =>
    ((norm_le_pi_norm A.1 l).trans hn1).trans_lt (by linarith [Real.two_le_pi])
  have hd2 : ∀l,‖A.2 l‖<Real.pi :=fun l =>
    ((norm_le_pi_norm A.2 l).trans hn2).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian n β c v w A 2 hd1 hd2]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,middleProj,fineProj,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
  have hs : 0≤(∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2) :=
    add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hb:=mul_le_mul_of_nonneg_left ha hβ0.le
  have hjl1:=(abs_le.mp hj1).1
  have hjl2:=(abs_le.mp hj2).1
  have he : 64*Real.exp 2≤β/204011942707200 :=by unfold couplingThreshold at hβ;linarith
  have hem:=mul_le_mul_of_nonneg_right he hs
  linarith

end TwoScale


end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField


noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open MeasureTheory Finset
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.RelativeBackground
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonAssembly SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open SU2WilsonAssembly.ScaleTwo.FullSource SU2WilsonBlockPilot SU2WilsonBlockIntegration
open CompactTransferGap

/-- The background term of the frozen covariance estimate is actual retained
coarse curvature; nontrivial coarse holonomies are unrestricted. -/
lemma curvatureSize_reference_le (n : ℕ) (c : CoarseConfig n) (p : Plaquette 4 (doubleIndex n)) :
    (curvatureSize n c (referenceField n c) p)^2≤2*SU2WilsonAssembly.ScaleTwo.plaquetteAction (lowerSite p.1,p.2) c := by
  rw [curvatureSize_sq]
  unfold backgroundPlaquette
  rw [sectionField_referenceField,holonomy_referenceLift]
  split_ifs
  · rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  · rw [SU2WilsonAssembly.Periodic.potential_one]
    simpa only [mul_zero,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using mul_nonneg (by norm_num : (0:ℝ)≤2) (potential_bounds _).1

/-- A volume-uniform exponential moment pays the squared background curvature
appearing in the actual local Hessian and covariance budgets. -/
theorem integral_exp_reference_curvature_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫c,Real.exp ((coarseSourceScale/2)*β*(curvatureSize n c (referenceField n c) p)^2) ∂coarseLaw n β)≤
      Real.exp (4*Periodic.partitionCost) := by
  let q : Plaquette 4 n:=(lowerSite p.1,p.2)
  have hp (c : CoarseConfig n) :
      Real.exp ((coarseSourceScale/2)*β*(curvatureSize n c (referenceField n c) p)^2)≤
        Real.exp (coarseSourceScale*β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q c) := by
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left (curvatureSize_reference_le n c p)
      (show 0≤(coarseSourceScale/2)*β from mul_nonneg (div_nonneg coarseSourceScale_pos.le (by norm_num)) hβ.le)
    change _≤coarseSourceScale*β*SU2WilsonAssembly.ScaleTwo.plaquetteAction (lowerSite p.1,p.2) c
    nlinarith
  have href (l : Link 4 (doubleIndex n)) : Continuous (fun c : CoarseConfig n => WilsonBlockGauge.referenceLift c l) := by
    unfold WilsonBlockGauge.referenceLift
    split_ifs <;> fun_prop
  have hc : Continuous (fun c : CoarseConfig n => curvatureSize n c (referenceField n c) p) := by
    unfold curvatureSize backgroundPlaquette
    simp only [sectionField_referenceField]
    unfold StrongCouplingCrossing.holonomy
    fun_prop
  have h:=integral_mono (IntegralKernel.integrable_continuous_fun (coarseLaw n β) (by fun_prop))
    (IntegralKernel.integrable_continuous_fun (coarseLaw n β) (by fun_prop)) hp
  apply h.trans
  simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul] using
    coarse_plaquette_set_source_le n hβ {q}

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge WilsonDyadicGeometry
open Mettapedia.ProbabilityTheory.LogConcave
open _root_.ProbabilityTheory

/-- A boundary direction sees only incident plaquettes, independently of volume. -/
theorem translatedAction_hessian_single_bound (n : ℕ) (c : CoarseConfig n) (u : Field n)
    {A : LogField n} (hA : ‖A‖≤1) (h : LogField n) (j : CoTreeLink n) (v : Vector) :
    |iteratedFDeriv ℝ 2 (translatedAction n c u) A ![h,Pi.single j v]|≤
      (1024*Real.exp 4)*‖h‖*‖v‖ := by
  rw [iteratedFDeriv_translatedAction]
  simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let f (p : Plaquette 4 (doubleIndex n)) :=
    iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c u p)) (plaquetteField n p A)
      (fun i => plaquetteField n p (![h,Pi.single j v] i))
  have hz (p : Plaquette 4 (doubleIndex n)) (hp : j.val.val∉support p) : f p=0 := by
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    exact plaquetteField_single_zero n p j v hp
  have hb (p : Plaquette 4 (doubleIndex n)) : |f p|≤(16*Real.exp 4)*‖h‖*‖v‖ := by
    have hn : ‖iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c u p)) (plaquetteField n p A)‖≤16*Real.exp 4 := by
      apply (norm_iteratedFDeriv_plaquette _ (by decide : 2≠0) _).trans
      norm_num only
      gcongr
      linarith [(norm_plaquetteField_apply_le n p A).trans hA]
    have hh := (iteratedFDeriv ℝ 2 (plaquette (backgroundPlaquette n c u p)) (plaquetteField n p A)).le_of_opNorm_le hn
      (fun i : Fin 2 => plaquetteField n p (![h,Pi.single j v] i))
    simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    have hv : ‖plaquetteField n p (Pi.single j v)‖≤‖v‖ := by
      simpa only [Pi.norm_single] using norm_plaquetteField_apply_le n p (Pi.single j v)
    apply hh.trans
    calc
      _ ≤ (16*Real.exp 4)*(‖h‖*‖v‖) := by gcongr;exact norm_plaquetteField_apply_le n p h
      _ = _ := by ring
  have hs:=abs_sum_plaquette_le n j f (by positivity) hz hb
  convert! hs using 1;ring

/-- Absolute mixed Hessian control needs no curvature hypothesis on exterior links. -/
theorem translatedHamiltonian_hessian_single_bound (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (c : CoarseConfig n) (u : Field n) {A : LogField n} (hA : ‖A‖≤chartRadius)
    (h : LogField n) (j : CoTreeLink n) (v : Vector) :
    |iteratedFDeriv ℝ 2 (translatedHamiltonian n β c u) A ![h,Pi.single j v]|≤
      hessianUpperCoefficient*β*‖h‖*‖v‖ := by
  have hβ1 : 1≤β := by
    have he : 1≤Real.exp 2 := Real.one_le_exp (by norm_num)
    unfold couplingThreshold at hβ
    nlinarith
  have hd : ∀l,‖A l‖<Real.pi := fun l =>
    ((norm_le_pi_norm A l).trans (hA.trans chartRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_translatedHamiltonian n β c u A 2 (contDiff_translatedAction n c u).contDiffAt hd]
  simp only [add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]
  have he : (∑l : CoTreeLink n,iteratedFDeriv ℝ 2 haarPotential (A l) (fun i => (![h,Pi.single j v] i) l))=
      iteratedFDeriv ℝ 2 haarPotential (A j) ![h j,v] := by
    convert haar_hessian_mixed_sum n A h j v using 1
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [he]
  have ha:=translatedAction_hessian_single_bound n c u (hA.trans chartRadius_le_one) h j v
  have hj:=haar_hessian_mixed_bound n (hA.trans chartRadius_le_one) h j v
  have hsum:=abs_add_le (β*iteratedFDeriv ℝ 2 (translatedAction n c u) A ![h,Pi.single j v])
    (iteratedFDeriv ℝ 2 haarPotential (A j) ![h j,v])
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤β)] at hsum
  have hba:=mul_le_mul_of_nonneg_left ha (by linarith : 0≤β)
  have hjb:=mul_le_mul_of_nonneg_right hβ1 (show 0≤64*Real.exp 2*‖h‖*‖v‖ by positivity)
  unfold hessianUpperCoefficient
  nlinarith

/-- A retained-background boundary score is local, including its Haar term. -/
lemma translatedHamiltonian_score_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (A B : LogField n)
    (hA : ∀l,‖A l‖<Real.pi) (hB : ∀l,‖B l‖<Real.pi)
    (j : CoTreeLink n) (v : Vector)
    (hne : ∀k : CoTreeLink n,dist j.val.val k.val.val≤1→A k=B k) :
    fderiv ℝ (translatedHamiltonian n β c u) A (Pi.single j v)=
      fderiv ℝ (translatedHamiltonian n β c u) B (Pi.single j v) := by
  have ha : fderiv ℝ (translatedAction n c u) A (Pi.single j v)=
      fderiv ℝ (translatedAction n c u) B (Pi.single j v) := by
    suffices hh : iteratedFDeriv ℝ 1 (translatedAction n c u) A (fun _ => Pi.single j v)=
        iteratedFDeriv ℝ 1 (translatedAction n c u) B (fun _ => Pi.single j v) by
      simpa only [iteratedFDeriv_one_apply] using hh
    rw [iteratedFDeriv_translatedAction,iteratedFDeriv_translatedAction]
    simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hj : j.val.val∈support p
    · rw [plaquetteField_congr n p A B (fun k hk => hne k (dist_coTree_le_of_common_plaquette n p j k hj hk))]
    · simp only [plaquetteField_single_zero n p j v hj,iteratedFDeriv_one_apply,map_zero]
  suffices hh : iteratedFDeriv ℝ 1 (translatedHamiltonian n β c u) A (fun _ => Pi.single j v)=
      iteratedFDeriv ℝ 1 (translatedHamiltonian n β c u) B (fun _ => Pi.single j v) by
    simpa only [iteratedFDeriv_one_apply] using hh
  rw [iteratedFDeriv_translatedHamiltonian n β c u A 1 (contDiff_translatedAction n c u).contDiffAt hA,
    iteratedFDeriv_translatedHamiltonian n β c u B 1 (contDiff_translatedAction n c u).contDiffAt hB]
  simp only [add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply,
    iteratedFDeriv_one_apply,ha]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=j
  · subst k
    rw [hne j (by simp)]
  · simp only [Pi.single_eq_of_ne hk,map_zero]

/-- A conservative score budget valid with curvature restricted only on
plaquettes touching the integrated variables. -/
def scoreVarianceCoefficient : ℝ := 26214400*hessianUpperCoefficient^2
lemma scoreVarianceCoefficient_pos : 0<scoreVarianceCoefficient := by
  unfold scoreVarianceCoefficient
  exact mul_pos (by norm_num) (sq_pos_of_pos hessianUpperCoefficient_pos)

lemma frozenScore_contDiffAt (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrr : 2*r<1) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖≤2*r) (j : CoTreeLink n) (v : Vector)
    (A : s → Vector) (hA : ‖A‖<1) :
    ContDiffAt ℝ 2 (fun X => fderiv ℝ (translatedHamiltonian n β c u)
      (freezeCoordinates s b X) (Pi.single j v)) A := by
  have hn : ‖freezeCoordinates s b A‖<1 := by
    refine (norm_freezeCoordinates_le s b A (le_max_of_le_left (norm_nonneg A))
      (le_max_left _ _) (fun l hl => (hb l hl).trans (le_max_right _ _))).trans_lt ?_
    exact max_lt hA hrr
  have hH := contDiffAt_translatedHamiltonian n β c u (contDiff_translatedAction n c u).contDiffAt
    (fun l => ((norm_le_pi_norm _ l).trans_lt hn).trans (by linarith [Real.two_le_pi]))
  exact ((hH.fderiv_right (by simp : (2:ℕ∞ω)+1≤ω)).comp A
    (contDiff_freezeCoordinates s b).contDiffAt).clm_apply contDiffAt_const

lemma fderiv_frozenScore (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (A : s → Vector)
    (hA : ∀l,‖freezeCoordinates s b A l‖<Real.pi) (j : CoTreeLink n) (v : Vector) (w : s → Vector) :
    fderiv ℝ (fun X => fderiv ℝ (translatedHamiltonian n β c u)
      (freezeCoordinates s b X) (Pi.single j v)) A w=
      iteratedFDeriv ℝ 2 (translatedHamiltonian n β c u) (freezeCoordinates s b A)
        ![insertCoordinates s w,Pi.single j v] := by
  have hh := ((contDiffAt_translatedHamiltonian n β c u (contDiff_translatedAction n c u).contDiffAt hA).fderiv_right (by simp : (1:ℕ∞ω)+1≤ω)).differentiableAt one_ne_zero
  have hp : HasFDerivAt (freezeCoordinates s b) (insertCoordinates s) A :=
    (insertCoordinates s).hasFDerivAt.add_const (fun l => if l∈s then 0 else b l)
  have hd := ((hh.hasFDerivAt.comp A hp).clm_apply (hasFDerivAt_const (Pi.single j v : LogField n) A)).fderiv
  simp only [Function.comp_apply] at hd
  rw [hd,iteratedFDeriv_two_apply]
  simp

/-- Boundary score variance has the correct O(beta) scale without assuming
joint convexity in the held coordinates. -/
theorem frozenLaw_score_variance_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (u : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c u s) (j : CoTreeLink n) (v : Vector) :
    variance (fun A => fderiv ℝ (translatedHamiltonian n β c u)
      (freezeCoordinates s b A) (Pi.single j v)) (frozenLaw n β r c u s b)≤
      scoreVarianceCoefficient*β*‖v‖^2 := by
  have hβ0:=couplingThreshold_pos.trans_le hβ
  have hr1:=hrr.trans_lt chartRadius_lt_one
  let F (A : s → Vector) := fderiv ℝ (translatedHamiltonian n β c u) (freezeCoordinates s b A) (Pi.single j v)
  have hgrad (A : s → Vector) (hA : ‖A‖≤2*r) :
      (∑i : s × Fin 3,(fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤
        (hessianUpperCoefficient*β*‖v‖)^2 := by
    apply (sum_blockBasis_sq_le_opNorm_sq (fderiv ℝ F A)).trans
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity [hessianUpperCoefficient_pos])).mpr
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [hessianUpperCoefficient_pos])
    intro w
    rw [Real.norm_eq_abs]
    dsimp only [F]
    have hn := (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr
    rw [fderiv_frozenScore n β c u s b A (fun l =>
      ((norm_le_pi_norm _ l).trans (hn.trans chartRadius_le_one)).trans_lt (by linarith [Real.two_le_pi]))]
    apply (translatedHamiltonian_hessian_single_bound n hβ c u hn (insertCoordinates s w) j v).trans
    calc
      _ ≤ hessianUpperCoefficient*β*‖w‖*‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_insertCoordinates_le s w)
            (mul_nonneg hessianUpperCoefficient_pos.le hβ0.le)) (norm_nonneg v)
      _ = _ := by ring
  have hh := euclideanBlock_variance_le_of_local_observable hr hr1
    (fun A => translatedHamiltonian n β c u (freezeCoordinates s b A)) F
    (fun _ => (hessianUpperCoefficient*β*‖v‖)^2)
    (contDiffAt_frozenHamiltonian n β c u hr hr1 s b hb)
    (frozenScore_contDiffAt n β c u hr hr1 s b hb j v) contDiff_const
    (show 0<β/26214400 by positivity) (by
      intro A hA w
      rw [hessian_frozenHamiltonian n β c u hr hr1 s b hb A hA w]
      have hd := translatedHamiltonian_hessian_coercive n hβ c u
        ((norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr)
        (insertCoordinates s w) (hc.insert n c u s w)
      simpa only [sum_norm_sq_insertCoordinates] using hd) hgrad
  have := frozenLaw_probability n β hr hrr c u s b hb
  change variance F (frozenLaw n β r c u s b)≤
    (∫_A,(hessianUpperCoefficient*β*‖v‖)^2 ∂frozenLaw n β r c u s b)/(β/26214400) at hh
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  apply hh.trans_eq
  unfold scoreVarianceCoefficient
  field_simp [hβ0.ne']

theorem translatedHamiltonian_hessian_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    (A : LogField n) (hA : ∀l,‖A l‖<Real.pi) (j k : CoTreeLink n) (v w : Vector)
    (hjk : 1<dist j.val.val k.val.val) :
    iteratedFDeriv ℝ 2 (translatedHamiltonian n β c u) A ![Pi.single j v,Pi.single k w]=0 := by
  have hn : j≠k := by intro h;subst k;norm_num at hjk
  rw [iteratedFDeriv_translatedHamiltonian n β c u A 2 (contDiff_translatedAction n c u).contDiffAt hA]
  simp only [add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply,
    translatedAction_hessian_local n c u A j k v w hjk,mul_zero,zero_add]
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

/-- The exact local negative logarithmic normalizer at a retained background. -/
def frozenLogPartition (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) : ℝ :=
  -Real.log (∫A in Metric.ball (0 : s → Vector) r,
    Real.exp (-translatedHamiltonian n β c u (freezeCoordinates s b A)))

theorem contDiffAt_frozenLogPartition (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (u : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∉s,‖b l‖≤2*r) :
    ContDiffAt ℝ 2 (frozenLogPartition n β r c u s) b := by
  have hR : max r (2*r)<Real.pi := by
    rw [max_eq_right (by linarith)]
    exact (hrr.trans_lt chartRadius_lt_one).trans (by linarith [Real.two_le_pi])
  exact contDiffAt_frozen_log_partition_of_local hr hR (translatedHamiltonian n β c u)
    (fun A hA => (contDiffAt_translatedHamiltonian n β c u (contDiff_translatedAction n c u).contDiffAt
      (fun l => (norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)) s b hb

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.RelativeBackground

end


/-! ## Local geometry and mixing of the joint two-scale chart

Both coordinate families retain their original fine-lattice positions.
Local reference curvature suffices for the frozen-region estimates; no
whole-volume small-field event is assumed.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open scoped BigOperators Classical Quaternion ContDiff
open MeasureTheory Set
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.TwoScale
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo
open SU2WilsonAssembly.ScaleTwo.TreeGauge WilsonDyadicGeometry StrongCouplingCrossing WilsonBlockGauge WilsonMaxwellBlock

abbrev Coordinate (n : ℕ) :=CoTreeLink n ⊕ CoTreeLink (doubleIndex n)
local instance (n : ℕ) : Fintype (Coordinate n) :=
  ⟨Finset.univ.disjSum Finset.univ,by rintro (i|i) <;> simp⟩

def coordinatePosition (n : ℕ) : Coordinate n → Link 4 (doubleIndex (doubleIndex n)) :=
  Sum.elim (fun l => blockEdge l.val.val 1) (fun l => l.val.val)

lemma coordinatePosition_injective (n : ℕ) : Function.Injective (coordinatePosition n) := by
  intro i j hij
  cases i with
  | inl l =>
    cases j with
    | inl k =>
      have h:=congrArg Prod.fst (@blockEdge_injective 4 (doubleIndex n)
        (l.val.val,1) (k.val.val,1) hij)
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
    | inr k =>
      have h : k.val.val∈Set.range (blockPair (d:=4) (n:=doubleIndex n)) :=
        ⟨Sum.inr l.val.val,hij⟩
      exact (k.val.property h).elim
  | inr l =>
    cases j with
    | inl k =>
      have h : l.val.val∈Set.range (blockPair (d:=4) (n:=doubleIndex n)) :=
        ⟨Sum.inr k.val.val,hij.symm⟩
      exact (l.val.property h).elim
    | inr k => exact congrArg Sum.inr (Subtype.ext (Subtype.ext hij))

def lowerPlaquette {n : ℕ} (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    Plaquette 4 (doubleIndex n) := (lowerSite p.1,p.2)

lemma lower_linkAt_mem_support {n : ℕ} (p : Plaquette 4 (doubleIndex (doubleIndex n))) (i : Fin 4) :
    (lowerSite (linkAt p i).1,(linkAt p i).2)∈support (lowerPlaquette p) := by
  apply Finset.mem_image.mpr
  have he : ∃j : Fin 4,(lowerSite (linkAt p i).1,(linkAt p i).2)=linkAt (lowerPlaquette p) j := by
    fin_cases i
    · exact ⟨0,rfl⟩
    · by_cases h : parity p.1 p.2.1.1=1
      · exact ⟨1,by simp [linkAt,lowerPlaquette,lowerSite_add_step,h]⟩
      · exact ⟨3,by simp [linkAt,lowerPlaquette,lowerSite_add_step,h]⟩
    · by_cases h : parity p.1 p.2.1.2=1
      · exact ⟨2,by simp [linkAt,lowerPlaquette,lowerSite_add_step,h]⟩
      · exact ⟨0,by simp [linkAt,lowerPlaquette,lowerSite_add_step,h]⟩
    · exact ⟨3,rfl⟩
  obtain ⟨j,hj⟩:=he
  exact ⟨j,Finset.mem_univ _,hj.symm⟩

def coordinateColour (n : ℕ) : Coordinate n → Fin 2 × (Fin 4 × ZMod 2) :=
  Sum.elim (fun l => (0,linkColour l.val.val)) (fun l => (1,linkColour l.val.val))

def coordinateSupport (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) : Finset (Coordinate n) :=
  Finset.univ.filter (fun j => match j with
    | Sum.inl l => l.val.val∈support (lowerPlaquette p)
    | Sum.inr l => l.val.val∈support p)

lemma coordinate_eq_of_colour_eq_of_mem_support (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n)))
    {i j : Coordinate n} (hi : i∈coordinateSupport n p) (hj : j∈coordinateSupport n p)
    (hcol : coordinateColour n i=coordinateColour n j) : i=j := by
  cases i with
  | inl l =>
    cases j with
    | inl k =>
      apply congrArg Sum.inl
      apply coTree_eq_of_colour_eq_of_mem_support n (lowerPlaquette p)
      · simpa only [coordinateSupport,Finset.mem_filter,Finset.mem_univ,true_and] using hi
      · simpa only [coordinateSupport,Finset.mem_filter,Finset.mem_univ,true_and] using hj
      · exact congrArg Prod.snd hcol
    | inr k =>
      have h : (0 : Fin 2)=1 :=congrArg Prod.fst hcol
      exact (by decide : (0:Fin 2)≠1) h |>.elim
  | inr l =>
    cases j with
    | inl k =>
      have h : (1 : Fin 2)=0 :=congrArg Prod.fst hcol
      exact (by decide : (1:Fin 2)≠0) h |>.elim
    | inr k =>
      apply congrArg Sum.inr
      apply coTree_eq_of_colour_eq_of_mem_support (doubleIndex n) p
      · simpa only [coordinateSupport,Finset.mem_filter,Finset.mem_univ,true_and] using hi
      · simpa only [coordinateSupport,Finset.mem_filter,Finset.mem_univ,true_and] using hj
      · exact congrArg Prod.snd hcol

lemma card_coordinateColours : Fintype.card (Fin 2 × (Fin 4 × ZMod 2))=16 :=by
  simp

lemma plaquetteField_congr (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n)))
    (A B : LogPair n)
    (hAB : ∀j∈coordinateSupport n p,Sum.elim A.1 A.2 j=Sum.elim B.1 B.2 j) :
    plaquetteField n p A=plaquetteField n p B := by
  have h1 : SU2WilsonSmallField.plaquetteField n (lowerPlaquette p) A.1=
      SU2WilsonSmallField.plaquetteField n (lowerPlaquette p) B.1 := by
    apply SU2WilsonSmallField.plaquetteField_congr
    intro l hl
    exact hAB (Sum.inl l) (by simp [coordinateSupport,hl])
  have h2 : SU2WilsonSmallField.plaquetteField (doubleIndex n) p A.2=
      SU2WilsonSmallField.plaquetteField (doubleIndex n) p B.2 := by
    apply SU2WilsonSmallField.plaquetteField_congr
    intro l hl
    exact hAB (Sum.inr l) (by simp [coordinateSupport,hl])
  have hf (i : Fin 4) : fineField n A (linkAt p i)=fineField n B (linkAt p i) :=
    congrFun h2 i
  have hm (i : Fin 4) : middleField n A (linkAt p i)=middleField n B (linkAt p i) := by
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (lower_linkAt_mem_support p i)
    have he:=congrFun h1 j
    simp only [SU2WilsonSmallField.plaquetteField_apply,hj] at he
    simp only [middleField,ContinuousLinearMap.pi_apply]
    split_ifs
    · exact he
    · rfl
  rw [plaquetteField_apply,plaquetteField_apply]
  simp only [hf,hm]

lemma dist_parent_anchor_le (n : ℕ) (l : Link 4 (doubleIndex (doubleIndex n))) :
    dist l (blockEdge (lowerSite l.1,l.2) 1)≤2 := by
  have ha : blockEdge (lowerSite l.1,l.2) 1=
      (embed (lowerSite l.1) (WilsonMaxwellBlock.Cell.corner (Pi.single l.2 (1:Fin 2))),l.2) := by
    rw [blockEdge_one]
    apply Prod.ext
    · funext i
      by_cases hi : i=l.2
      · subst i
        simp [embed,WilsonMaxwellBlock.Cell.corner_apply,doubleSite,step]
      · simp [embed,WilsonMaxwellBlock.Cell.corner_apply,doubleSite,step,hi]
    · rfl
  rw [ha]
  simpa only [embed_lowerSite_parity] using
    dist_embed_le_two (lowerSite l.1) (WilsonMaxwellBlock.Cell.corner (parity l.1))
      (WilsonMaxwellBlock.Cell.corner (Pi.single l.2 (1:Fin 2))) l.2 l.2


lemma dist_parent_zero_le (n : ℕ) (l : Link 4 (doubleIndex (doubleIndex n))) :
    dist l (blockEdge (lowerSite l.1,l.2) 0)≤2 := by
  have h := dist_embed_le_two (lowerSite l.1)
    (WilsonMaxwellBlock.Cell.corner (parity l.1)) (0 : Fin 4 → Fin 3) l.2 l.2
  have hz : embed (lowerSite l.1) (0 : Fin 4 → Fin 3)=doubleSite (lowerSite l.1) :=by
    funext i
    simp [embed,doubleSite]
  rw [hz] at h
  simpa only [embed_lowerSite_parity,blockEdge_zero] using h

lemma coordinateSupport_position_dist_le (n : ℕ)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) (j : Coordinate n)
    (hj : j∈coordinateSupport n p) :
    dist (coordinatePosition n j) (linkAt p 0)≤5 := by
  cases j with
  | inl l =>
    have hl : l.val.val∈support (lowerPlaquette p) :=by simpa [coordinateSupport] using hj
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hl
    have h1:=dist_blockEdge_halves_le l.val.val
    have h2:=dist_blockEdge_zero l.val.val (linkAt (lowerPlaquette p) 0)
    have h3:=WilsonMaxwellBlock.Spatial.dist_boundary_le (lowerPlaquette p) i 0
    rw [hi] at h3
    have h4:=dist_parent_zero_le n (linkAt p 0)
    have he : (lowerSite (linkAt p 0).1,(linkAt p 0).2)=linkAt (lowerPlaquette p) 0:=rfl
    rw [he] at h4
    have ht:=dist_triangle4 (blockEdge l.val.val 1) (blockEdge l.val.val 0)
      (blockEdge (linkAt (lowerPlaquette p) 0) 0) (linkAt p 0)
    rw [dist_comm (blockEdge l.val.val 0) (blockEdge l.val.val 1)] at h1
    rw [dist_comm (linkAt p 0) (blockEdge (linkAt (lowerPlaquette p) 0) 0)] at h4
    change dist (blockEdge l.val.val 1) (linkAt p 0)≤5
    linarith
  | inr l =>
    have hl : l.val.val∈support p :=by simpa [coordinateSupport] using hj
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hl
    have hd:=WilsonMaxwellBlock.Spatial.dist_boundary_le p i 0
    rw [hi] at hd
    exact hd.trans (by norm_num)

lemma coordinateSupport_dist_le (n : ℕ)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) {i j : Coordinate n}
    (hi : i∈coordinateSupport n p) (hj : j∈coordinateSupport n p) :
    dist (coordinatePosition n i) (coordinatePosition n j)≤10 := by
  have ht:=dist_triangle (coordinatePosition n i) (linkAt p 0) (coordinatePosition n j)
  rw [dist_comm (linkAt p 0)] at ht
  linarith [coordinateSupport_position_dist_le n p i hi,coordinateSupport_position_dist_le n p j hj]

open Mettapedia.ProbabilityTheory.LogConcave

def coordinatePair (n : ℕ) : (Coordinate n → Vector) ≃L[ℝ] LogPair n :=
  ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => Vector)

@[simp] lemma coordinatePair_fst (n : ℕ) (A : Coordinate n → Vector) (l : CoTreeLink n) :
    (coordinatePair n A).1 l=A (Sum.inl l) :=rfl
@[simp] lemma coordinatePair_snd (n : ℕ) (A : Coordinate n → Vector) (l : CoTreeLink (doubleIndex n)) :
    (coordinatePair n A).2 l=A (Sum.inr l) :=rfl

lemma norm_coordinatePair (n : ℕ) (A : Coordinate n → Vector) : ‖coordinatePair n A‖=‖A‖ :=by
  apply le_antisymm
  · rw [Prod.norm_def]
    apply max_le
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr (fun l => norm_le_pi_norm A (Sum.inl l))
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr (fun l => norm_le_pi_norm A (Sum.inr l))
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (coordinatePair n A))).mpr
    rintro (l|l)
    · exact (norm_le_pi_norm (coordinatePair n A).1 l).trans (norm_fst_le _)
    · exact (norm_le_pi_norm (coordinatePair n A).2 l).trans (norm_snd_le _)

lemma coordinatePair_energy (n : ℕ) (A : Coordinate n → Vector) :
    (∑l : CoTreeLink n,‖(coordinatePair n A).1 l‖^2)+
      (∑l : CoTreeLink (doubleIndex n),‖(coordinatePair n A).2 l‖^2)=∑j,‖A j‖^2 :=by
  simp only [Fintype.sum_sum_type,coordinatePair_fst,coordinatePair_snd]

lemma plaquetteField_insert_eq_zero (n : ℕ) (s : Finset (Coordinate n))
    (p : Plaquette 4 (doubleIndex (doubleIndex n)))
    (hn : ¬∃j∈s,j∈coordinateSupport n p) (h : s → Vector) :
    plaquetteField n p (coordinatePair n (insertCoordinates s h))=0 :=by
  apply (plaquetteField_congr n p (coordinatePair n (insertCoordinates s h)) 0 ?_).trans (map_zero _)
  intro j hj
  have hs : j∉s:=fun hs => hn ⟨j,hs,hj⟩
  cases j <;> simp [insertCoordinates_apply,hs]

lemma configuration_eq_of_near (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A B : Coordinate n → Vector) (l : Link 4 (doubleIndex (doubleIndex n)))
    (hAB : ∀j : Coordinate n,dist (coordinatePosition n j) l≤2→A j=B j) :
    configuration n c v w (coordinatePair n A) l=configuration n c v w (coordinatePair n B) l :=by
  have hf : fineField n (coordinatePair n A) l=fineField n (coordinatePair n B) l :=by
    apply extendField_congr_at
    intro j hj
    exact hAB (Sum.inr j) (by simp [coordinatePosition,hj])
  have hm : middleField n (coordinatePair n A) l=middleField n (coordinatePair n B) l :=by
    simp only [middleField,ContinuousLinearMap.pi_apply]
    split_ifs
    · apply extendField_congr_at
      intro j hj
      apply hAB (Sum.inl j)
      change dist (blockEdge j.val.val 1) l≤2
      rw [hj,dist_comm]
      exact dist_parent_anchor_le n l
    · rfl
  simp only [configuration_eq,hf,hm]

/-- The reference need only have small curvature near the integrated coordinates. -/
structure CurvatureAdmissible (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) : Prop where
  plaquette : ∀p,(∃j∈s,j∈coordinateSupport n p)→curvatureSize n c v w p≤curvatureRadius
  bridge : ∀p : Plaquette 4 (doubleIndex n),
    (∃j∈s,dist (coordinatePosition n j) (blockPlaquetteBridge p)≤2)→
      length (holonomy (fun i => configuration n c v w 0 (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600

lemma CurvatureAdmissible.mono {n : ℕ} {c : CoarseConfig n} {v : Field n} {w : Field (doubleIndex n)}
    {s t : Finset (Coordinate n)} (hc : CurvatureAdmissible n c v w s) (ht : t⊆s) :
    CurvatureAdmissible n c v w t :=by
  constructor
  · rintro p ⟨j,hj,hp⟩
    exact hc.plaquette p ⟨j,ht hj,hp⟩
  · rintro p ⟨j,hj,hp⟩
    exact hc.bridge p ⟨j,ht hj,hp⟩

lemma CurvatureAdmissible.insert (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (hc : CurvatureAdmissible n c v w s) (h : s → Vector)
    (p : Plaquette 4 (doubleIndex (doubleIndex n)))
    (hp : plaquetteField n p (coordinatePair n (insertCoordinates s h))≠0) :
    curvatureSize n c v w p≤curvatureRadius :=by
  apply hc.plaquette p
  by_contra hn
  exact hp (plaquetteField_insert_eq_zero n s p hn h)

lemma CurvatureAdmissible.bridge_insert (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (hc : CurvatureAdmissible n c v w s) (h : s → Vector)
    (t : ℝ) (p : Plaquette 4 (doubleIndex n))
    (hp : configuration n c v w (t • coordinatePair n (insertCoordinates s h)) (blockPlaquetteBridge p)≠
      configuration n c v w 0 (blockPlaquetteBridge p)) :
    length (holonomy (fun i => configuration n c v w 0 (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600 :=by
  apply hc.bridge p
  by_contra hn
  apply hp
  have he := configuration_eq_of_near n c v w (t • insertCoordinates s h) 0 (blockPlaquetteBridge p) (by
    intro j hj
    have hs : j∉s:=fun hs => hn ⟨j,hs,hj⟩
    simp only [Pi.smul_apply,insertCoordinates_apply,dite_eq_right hs,smul_zero,Pi.zero_apply])
  simpa only [map_smul,map_zero] using he


open _root_.ProbabilityTheory
open scoped Topology ENNReal

lemma contDiffAt_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (h1 : ∀l,‖A.1 l‖<Real.pi) (h2 : ∀l,‖A.2 l‖<Real.pi) :
    ContDiffAt ℝ ω (hamiltonian n β c v w) A :=by
  have hj1 : ContDiffAt ℝ ω (fun B : LogPair n => ∑l : CoTreeLink n,haarPotential (B.1 l)) A :=
    ContDiffAt.sum (fun l _ => (ContDiffAt.comp (g:=haarPotential) (f:=middleProj n l) A (contDiffAt_haarPotential (h1 l))
      (middleProj n l).contDiff.contDiffAt))
  have hj2 : ContDiffAt ℝ ω (fun B : LogPair n => ∑l : CoTreeLink (doubleIndex n),haarPotential (B.2 l)) A :=
    ContDiffAt.sum (fun l _ => (ContDiffAt.comp (g:=haarPotential) (f:=fineProj n l) A (contDiffAt_haarPotential (h2 l))
      (fineProj n l).contDiff.contDiffAt))
  exact (((contDiffAt_const.mul (contDiff_action n c v w).contDiffAt).add hj1).add hj2).congr_of_eventuallyEq
    (hamiltonian_locally_eq_sum n β c v w h1 h2)

def hessianUpperCoefficient : ℝ :=32768*Real.exp 8+64*Real.exp 2
lemma hessianUpperCoefficient_pos : 0<hessianUpperCoefficient :=by unfold hessianUpperCoefficient;positivity

lemma hamiltonian_hessian_upper (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : LogPair n} (hA : ‖A‖≤chartRadius) (h : LogPair n) :
    iteratedFDeriv ℝ 2 (hamiltonian n β c v w) A (fun _ => h)≤
      (hessianUpperCoefficient*β)*((∑l : CoTreeLink n,‖h.1 l‖^2)+
        (∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2)) :=by
  have hβ1 : 1≤β :=by
    have he : 1≤Real.exp 2:=Real.one_le_exp (by norm_num)
    unfold couplingThreshold at hβ
    nlinarith
  have ha:=(abs_le.mp (action_hessian_upper n c v w (hA.trans chartRadius_le_one) h)).2
  have hn1 : ‖A.1‖≤1:=(norm_fst_le A).trans (hA.trans chartRadius_le_one)
  have hn2 : ‖A.2‖≤1:=(norm_snd_le A).trans (hA.trans chartRadius_le_one)
  have hj1:=(abs_le.mp (haar_hessian_form_bound n hn1 h.1)).2
  have hj2:=(abs_le.mp (haar_hessian_form_bound (doubleIndex n) hn2 h.2)).2
  have hd1 : ∀l,‖A.1 l‖<Real.pi:=fun l =>
    ((norm_le_pi_norm A.1 l).trans hn1).trans_lt (by linarith [Real.two_le_pi])
  have hd2 : ∀l,‖A.2 l‖<Real.pi:=fun l =>
    ((norm_le_pi_norm A.2 l).trans hn2).trans_lt (by linarith [Real.two_le_pi])
  rw [iteratedFDeriv_hamiltonian n β c v w A 2 hd1 hd2]
  simp only [add_apply,smul_apply,smul_eq_mul,sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,middleProj,fineProj,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
  have hs : 0≤(∑l : CoTreeLink n,‖h.1 l‖^2)+(∑l : CoTreeLink (doubleIndex n),‖h.2 l‖^2):=
    add_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hba:=mul_le_mul_of_nonneg_left ha (by linarith : 0≤β)
  have hjb:=mul_le_mul_of_nonneg_right hβ1 (mul_nonneg (by positivity : 0≤64*Real.exp 2) hs)
  unfold hessianUpperCoefficient
  nlinarith

lemma chartRadius_lt_one : chartRadius<1 :=by
  have he:=Real.one_le_exp (by norm_num : (0:ℝ)≤8)
  unfold chartRadius
  apply (div_lt_one (by positivity)).mpr
  nlinarith

def frozenLaw (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) : Measure (s → Vector) :=
  (volume.restrict (Metric.ball 0 r)).tilted
    (fun A => -hamiltonian n β c v w (coordinatePair n (freezeCoordinates s b A)))

lemma contDiffAt_frozenHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {r : ℝ} (hrr : 2*r<1) (s : Finset (Coordinate n)) (b : Coordinate n → Vector)
    (hb : ∀l∉s,‖b l‖≤2*r) (A : s → Vector) (hA : ‖A‖<1) :
    ContDiffAt ℝ 2 (fun X => hamiltonian n β c v w (coordinatePair n (freezeCoordinates s b X))) A :=by
  have hn : ‖coordinatePair n (freezeCoordinates s b A)‖<1 :=by
    rw [norm_coordinatePair]
    refine (norm_freezeCoordinates_le s b A (le_max_of_le_left (norm_nonneg A))
      (le_max_left _ _) (fun l hl => (hb l hl).trans (le_max_right _ _))).trans_lt ?_
    exact max_lt hA hrr
  have hp1 : ∀l,‖(coordinatePair n (freezeCoordinates s b A)).1 l‖<Real.pi:=fun l =>
    (((norm_le_pi_norm _ l).trans (norm_fst_le _)).trans_lt hn).trans (by linarith [Real.two_le_pi])
  have hp2 : ∀l,‖(coordinatePair n (freezeCoordinates s b A)).2 l‖<Real.pi:=fun l =>
    (((norm_le_pi_norm _ l).trans (norm_snd_le _)).trans_lt hn).trans (by linarith [Real.two_le_pi])
  exact ((contDiffAt_hamiltonian n β c v w hp1 hp2).of_le (by simp)).comp A
    (f := fun X => coordinatePair n (freezeCoordinates s b X))
    ((coordinatePair n).contDiff.comp (contDiff_freezeCoordinates s b)).contDiffAt

lemma hessian_frozenHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrr : 2*r<1) (s : Finset (Coordinate n)) (b : Coordinate n → Vector)
    (hb : ∀l∉s,‖b l‖≤2*r) (A : s → Vector) (hA : ‖A‖≤2*r) (h : s → Vector) :
    fderiv ℝ (fderiv ℝ (fun X => hamiltonian n β c v w (coordinatePair n (freezeCoordinates s b X)))) A h h=
      iteratedFDeriv ℝ 2 (hamiltonian n β c v w) (coordinatePair n (freezeCoordinates s b A))
        (fun _ => coordinatePair n (insertCoordinates s h)) :=by
  have hH : ContDiffOn ℝ 2 (hamiltonian n β c v w) (Metric.ball 0 1) :=by
    intro X hX
    have hx : ‖X‖<1:=by simpa only [Metric.mem_ball,dist_zero_right] using hX
    exact ((contDiffAt_hamiltonian n β c v w
      (fun l => (((norm_le_pi_norm X.1 l).trans (norm_fst_le X)).trans_lt hx).trans (by linarith [Real.two_le_pi]))
      (fun l => (((norm_le_pi_norm X.2 l).trans (norm_snd_le X)).trans_lt hx).trans (by linarith [Real.two_le_pi]))).of_le (by simp)).contDiffWithinAt
  have hn : ‖coordinatePair n (freezeCoordinates s b A)‖<1:=by
    rw [norm_coordinatePair]
    exact (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans_lt hrr
  have he : (fun X => hamiltonian n β c v w (coordinatePair n (freezeCoordinates s b X)))=
      (fun X => hamiltonian n β c v w
        (((coordinatePair n).toContinuousLinearMap.comp (insertCoordinates s)) X+
          coordinatePair n (fun l => if l∈s then 0 else b l))) :=by
    funext X
    simp only [freezeCoordinates,map_add,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  rw [he,hessian_comp_affine_apply_on_open (hamiltonian n β c v w)
    ((coordinatePair n).toContinuousLinearMap.comp (insertCoordinates s)) _ Metric.isOpen_ball hH A h h (by
      simpa only [Metric.mem_ball,dist_zero_right,ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,←map_add,freezeCoordinates] using hn)]
  simp only [iteratedFDeriv_two_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ←map_add,freezeCoordinates]

lemma frozenLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrr : 2*r≤chartRadius)
    (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) (s : Finset (Coordinate n))
    (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖≤2*r) :
    IsProbabilityMeasure (frozenLaw n β r c v w s b) :=by
  apply ball_tilted_probability _ hr
  intro A hA
  have hn : ‖A‖<1:=by
    have hAr : ‖A‖≤r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
    linarith [hrr.trans_lt chartRadius_lt_one]
  exact (contDiffAt_frozenHamiltonian n β c v w (hrr.trans_lt chartRadius_lt_one) s b hb A hn).continuousAt.continuousWithinAt

def tensorizationConstant : ℝ :=(3+2*hessianUpperCoefficient*204011942707200)^4
lemma tensorizationConstant_pos : 0<tensorizationConstant :=by
  have :=hessianUpperCoefficient_pos
  unfold tensorizationConstant
  positivity

abbrev colourOutside (n : ℕ) (s : Finset (Coordinate n)) (a : Fin 2 × (Fin 4 × ZMod 2)) :
    MeasurableSpace (s → Vector) :=
  MeasurableSpace.comap (fun b (i : {i : s // coordinateColour n i.val≠a}) => b i) inferInstance
lemma colourOutside_le (n : ℕ) (s : Finset (Coordinate n)) (a : Fin 2 × (Fin 4 × ZMod 2)) :
    colourOutside n s a≤(inferInstance : MeasurableSpace (s → Vector)) :=
  (show Measurable (fun (b : s → Vector) (i : {i : s // coordinateColour n i.val≠a}) => b i) by fun_prop).comap_le

theorem frozenLaw_approximate_tensorization (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v w s)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenLaw n β r c v w s b)) :
    variance F (frozenLaw n β r c v w s b)≤tensorizationConstant*
      (∑a : Fin 2 × (Fin 4 × ZMod 2),variance
        (F-MeasureTheory.condExp (colourOutside n s a) (frozenLaw n β r c v w s b) F)
        (frozenLaw n β r c v w s b)) :=by
  have hβ0 : 0<β:=couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1:=hrr.trans_lt chartRadius_lt_one
  have hh:=euclideanBlock_variance_colours_le hr hr1
    (fun A => hamiltonian n β c v w (coordinatePair n (freezeCoordinates s b A)))
    (contDiffAt_frozenHamiltonian n β c v w hr1 s b hb)
    (show 0<β/204011942707200 by positivity)
    (show 0≤hessianUpperCoefficient*β by have :=hessianUpperCoefficient_pos;positivity)
    (by
      intro A hA h
      rw [hessian_frozenHamiltonian n β c v w hr hr1 s b hb A hA h]
      have hn : ‖coordinatePair n (freezeCoordinates s b A)‖≤chartRadius:=by
        rw [norm_coordinatePair]
        exact (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr
      have hd:=hamiltonian_hessian_coercive n hβ c v w hn (coordinatePair n (insertCoordinates s h))
        (hc.bridge_insert n c v w s h) (hc.insert n c v w s h)
      simpa only [coordinatePair_energy,sum_norm_sq_insertCoordinates] using hd)
    (by
      intro A hA h
      rw [hessian_frozenHamiltonian n β c v w hr hr1 s b hb A hA h]
      have hn : ‖coordinatePair n (freezeCoordinates s b A)‖≤chartRadius:=by
        rw [norm_coordinatePair]
        exact (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr
      have hd:=hamiltonian_hessian_upper n hβ c v w hn (coordinatePair n (insertCoordinates s h))
      simpa only [coordinatePair_energy,sum_norm_sq_insertCoordinates] using hd)
    4 (κ:=Fin 2 × (Fin 4 × ZMod 2)) (by norm_num) (fun j => coordinateColour n j.val) F hF
  have he : (3+2*(hessianUpperCoefficient*β)/(β/204011942707200))^4=tensorizationConstant:=by
    unfold tensorizationConstant
    field_simp [hβ0.ne']
  dsimp only at hh
  rw [he] at hh
  have hm (a : Fin 2 × (Fin 4 × ZMod 2)):=
    Mettapedia.ProbabilityTheory.ConditionalMoments.comap_subtype_restrict_congr (E:=Vector)
      (fun j : s => j∉Finset.univ.filter (fun j : s => coordinateColour n j.val=a))
      (fun j : s => coordinateColour n j.val≠a) (fun _ => by simp)
  simp_rw [hm] at hh
  exact hh


theorem frozenLaw_variance_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v w s)
    (F G : (s → Vector) → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀A,‖A‖≤2*r→
      (∑i : s × Fin 3,(fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤G A) :
    variance F (frozenLaw n β r c v w s b)≤
      (204011942707200/β)*(∫A,G A ∂frozenLaw n β r c v w s b) :=by
  have hβ0 : 0<β:=couplingThreshold_pos.trans_le hβ
  have hr1 : 2*r<1:=hrr.trans_lt chartRadius_lt_one
  have hh:=euclideanBlock_variance_le hr hr1
    (fun A => hamiltonian n β c v w (coordinatePair n (freezeCoordinates s b A))) F G
    (contDiffAt_frozenHamiltonian n β c v w hr1 s b hb) hF hG
    (show 0<β/204011942707200 by positivity) (by
      intro A hA h
      rw [hessian_frozenHamiltonian n β c v w hr hr1 s b hb A hA h]
      have hn : ‖coordinatePair n (freezeCoordinates s b A)‖≤chartRadius:=by
        rw [norm_coordinatePair]
        exact (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr
      have hd:=hamiltonian_hessian_coercive n hβ c v w hn (coordinatePair n (insertCoordinates s h))
        (hc.bridge_insert n c v w s h) (hc.insert n c v w s h)
      simpa only [coordinatePair_energy,sum_norm_sq_insertCoordinates] using hd) (by
      intro A hA
      convert! hgrad A hA using 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 3
      ext j
      by_cases hij : j=i <;> simp [hij])
  change variance F (frozenLaw n β r c v w s b)≤
    (∫A,G A ∂frozenLaw n β r c v w s b)/(β/204011942707200) at hh
  convert! hh using 1
  ring

def heatBathRate : ℝ :=1/(16*tensorizationConstant)
lemma heatBathRate_pos : 0<heatBathRate :=by
  have :=tensorizationConstant_pos
  unfold heatBathRate
  positivity

def frozenHeatBath (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (F : (s → Vector) → ℝ) : (s → Vector) → ℝ :=
  Mettapedia.ProbabilityTheory.ConditionalMoments.averageCondExp
    (μ:=frozenLaw n β r c v w s b) (colourOutside n s) F

theorem variance_frozenHeatBath_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v w s)
    (F : (s → Vector) → ℝ) (hF : MemLp F 2 (frozenLaw n β r c v w s b)) :
    variance (frozenHeatBath n β r c v w s b F) (frozenLaw n β r c v w s b)≤
      Real.exp (-heatBathRate)*variance F (frozenLaw n β r c v w s b) :=by
  have :=frozenLaw_probability n β hr hrr c v w s b hb
  have hh:=Mettapedia.ProbabilityTheory.ConditionalMoments.variance_averageCondExp_le_exp
    (colourOutside n s) (colourOutside_le n s) F hF tensorizationConstant_pos
    (frozenLaw_approximate_tensorization n hβ hr hrr c v w s b hb hc F hF)
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at hh
  simpa only [frozenHeatBath,heatBathRate,neg_div] using hh

/-- A volume-independent incidence envelope from the original-lattice geometry. -/
def coordinateIncidenceEnvelope : ℝ:=16*Real.exp 5*exponentialVolumeBound 4 1
lemma coordinateIncidenceEnvelope_pos : 0<coordinateIncidenceEnvelope :=by
  have h : 0<1-Real.exp (-((1:ℝ)/4)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  unfold coordinateIncidenceEnvelope exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  positivity

lemma sum_exp_coordinate_plaquette_le (n : ℕ) (j : Coordinate n) :
    (∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
      Real.exp (-dist (coordinatePosition n j) (linkAt p 0)))≤16*exponentialVolumeBound 4 1 :=by
  have h:=sum_linkAt_weight_le
    (fun l : Link 4 (doubleIndex (doubleIndex n))=>Real.exp (-dist (coordinatePosition n j) l))
    (fun _=>(Real.exp_pos _).le) (0:Fin 4)
  norm_num only [Nat.cast_ofNat] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤16)
  simpa only [neg_mul,one_mul] using sum_exp_dist_le (by norm_num : 0<4) (by norm_num : (0:ℝ)<1) (coordinatePosition n j)

lemma abs_sum_coordinateSupport_le (n : ℕ) (j : Coordinate n)
    (f : Plaquette 4 (doubleIndex (doubleIndex n)) → ℝ) {C : ℝ} (hC : 0≤C)
    (hz : ∀p,j∉coordinateSupport n p→f p=0) (hb : ∀p,|f p|≤C) :
    |∑p,f p|≤coordinateIncidenceEnvelope*C :=by
  have hp (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      |f p|≤(C*Real.exp 5)*Real.exp (-dist (coordinatePosition n j) (linkAt p 0)) :=by
    by_cases hj : j∈coordinateSupport n p
    · have hd:=coordinateSupport_position_dist_le n p j hj
      have he : 1≤Real.exp 5*Real.exp (-dist (coordinatePosition n j) (linkAt p 0)) :=by
        rw [←Real.exp_add]
        exact Real.one_le_exp (by linarith)
      apply (hb p).trans
      simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left he hC
    · rw [hz p hj,abs_zero]
      positivity
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun p _=>hp p)).trans
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_exp_coordinate_plaquette_le n j) (by positivity : 0≤C*Real.exp 5)).trans_eq
  unfold coordinateIncidenceEnvelope
  ring

lemma plaquetteField_coordinateSingle_zero (n : ℕ)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) (j : Coordinate n) (v : Vector)
    (hj : j∉coordinateSupport n p) :
    plaquetteField n p (coordinatePair n (Pi.single j v))=0 :=by
  apply (plaquetteField_congr n p (coordinatePair n (Pi.single j v)) 0 ?_).trans (map_zero _)
  intro k hk
  have hkj : k≠j:=fun h=>hj (h ▸ hk)
  cases k <;> change (Pi.single j v : Coordinate n → Vector) _=0 <;> simp only [Pi.single_eq_of_ne hkj]

/-- A boundary direction sees only an explicitly bounded local set of original
plaquettes; the estimate is independent of both reference fields. -/
theorem action_hessian_coordinateSingle_bound (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) {A : LogPair n} (hA : ‖A‖≤1)
    (h : LogPair n) (j : Coordinate n) (u : Vector) :
    |iteratedFDeriv ℝ 2 (action n c v w) A ![h,coordinatePair n (Pi.single j u)]|≤
      (coordinateIncidenceEnvelope*(64*Real.exp 8))*‖h‖*‖u‖ :=by
  rw [iteratedFDeriv_action]
  simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let f (p : Plaquette 4 (doubleIndex (doubleIndex n))) :=
    iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p A)
      (fun i=>plaquetteField n p (![h,coordinatePair n (Pi.single j u)] i))
  have hz (p : Plaquette 4 (doubleIndex (doubleIndex n))) (hp : j∉coordinateSupport n p) : f p=0 :=by
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    exact plaquetteField_coordinateSingle_zero n p j u hp
  have hb (p : Plaquette 4 (doubleIndex (doubleIndex n))) : |f p|≤(64*Real.exp 8)*‖h‖*‖u‖ :=by
    have hn : ‖iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p A)‖≤64*Real.exp 8 :=by
      apply (norm_iteratedFDeriv_wordPotential _ (by decide : 2≠0) _).trans
      norm_num only
      gcongr
      linarith [(norm_plaquetteField_le n p A).trans hA]
    have hh:=(iteratedFDeriv ℝ 2 (wordPotential (plaquetteBackground n c v w p)) (plaquetteField n p A)).le_of_opNorm_le hn
      (fun i : Fin 2=>plaquetteField n p (![h,coordinatePair n (Pi.single j u)] i))
    simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
    have hu : ‖plaquetteField n p (coordinatePair n (Pi.single j u))‖≤‖u‖ :=by
      simpa only [norm_coordinatePair,Pi.norm_single] using norm_plaquetteField_le n p (coordinatePair n (Pi.single j u))
    apply hh.trans
    calc
      _ ≤ (64*Real.exp 8)*(‖h‖*‖u‖) :=by gcongr; exact norm_plaquetteField_le n p h
      _ = _ :=by ring
  have hs:=abs_sum_coordinateSupport_le n j f (by positivity) hz hb
  convert! hs using 1
  ring


open Mettapedia.ProbabilityTheory.LogConcave
open _root_.ProbabilityTheory

/-- Both Haar families in the common independent-coordinate indexing. -/
lemma iteratedFDeriv_hamiltonian_coordinate (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (A : Coordinate n → Vector)
    (hA : ∀j,‖A j‖<Real.pi) (k : ℕ) (D : Fin k → Coordinate n → Vector) :
    iteratedFDeriv ℝ k (hamiltonian n β c v w) (coordinatePair n A) (fun i=>coordinatePair n (D i))=
      β*iteratedFDeriv ℝ k (action n c v w) (coordinatePair n A) (fun i=>coordinatePair n (D i))+
        ∑j : Coordinate n,iteratedFDeriv ℝ k haarPotential (A j) (fun i=>D i j) :=by
  rw [iteratedFDeriv_hamiltonian n β c v w (coordinatePair n A) k
    (fun l=>hA (.inl l)) (fun l=>hA (.inr l))]
  simp only [add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,middleProj,fineProj,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',coordinatePair_fst,coordinatePair_snd,
    Fintype.sum_sum_type]
  ring

def boundaryHessianCoefficient : ℝ:=coordinateIncidenceEnvelope*(64*Real.exp 8)+64*Real.exp 2
lemma boundaryHessianCoefficient_pos : 0<boundaryHessianCoefficient :=by
  have :=coordinateIncidenceEnvelope_pos
  unfold boundaryHessianCoefficient
  positivity

/-- A mixed boundary Hessian has a volume-independent absolute bound. No
curvature premise is imposed on the held coordinate. -/
theorem hamiltonian_hessian_coordinateSingle_bound (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    {A : Coordinate n → Vector} (hA : ‖A‖≤chartRadius)
    (h : Coordinate n → Vector) (j : Coordinate n) (u : Vector) :
    |iteratedFDeriv ℝ 2 (hamiltonian n β c v w) (coordinatePair n A)
      ![coordinatePair n h,coordinatePair n (Pi.single j u)]|≤
        boundaryHessianCoefficient*β*‖h‖*‖u‖ :=by
  have hβ1 : 1≤β :=by
    have he:=Real.one_le_exp (by norm_num : (0:ℝ)≤2)
    unfold couplingThreshold at hβ
    nlinarith
  have hd : ∀l,‖A l‖<Real.pi:=fun l=>
    ((norm_le_pi_norm A l).trans (hA.trans chartRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
  have he : (fun i : Fin 2=>coordinatePair n (![h,Pi.single j u] i))=
      ![coordinatePair n h,coordinatePair n (Pi.single j u)] :=by
    funext i
    fin_cases i <;> rfl
  have hid:=iteratedFDeriv_hamiltonian_coordinate n β c v w A hd 2 ![h,Pi.single j u]
  rw [he] at hid
  rw [hid]
  have hj : (∑l : Coordinate n,iteratedFDeriv ℝ 2 haarPotential (A l)
      (fun i : Fin 2=>(![h,Pi.single j u] i) l))=iteratedFDeriv ℝ 2 haarPotential (A j) ![h j,u] :=by
    rw [Finset.sum_eq_single j]
    · congr 1
      ext i
      fin_cases i <;> simp
    · intro k _ hkj
      apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
      change (Pi.single j u : Coordinate n → Vector) k=0
      simp only [Pi.single_eq_of_ne hkj]
    · simp
  rw [hj]
  have ha:=action_hessian_coordinateSingle_bound n c v w
    (A:=coordinatePair n A) (by simpa only [norm_coordinatePair] using hA.trans chartRadius_le_one)
    (coordinatePair n h) j u
  rw [norm_coordinatePair] at ha
  have hh:=(iteratedFDeriv ℝ 2 haarPotential (A j)).le_of_opNorm_le
    (norm_haarPotential_hessian_le ((norm_le_pi_norm A j).trans (hA.trans chartRadius_le_one))) ![h j,u]
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hh' : |iteratedFDeriv ℝ 2 haarPotential (A j) ![h j,u]|≤64*Real.exp 2*‖h‖*‖u‖ :=by
    apply hh.trans
    calc
      _ ≤(64*Real.exp 2)*(‖h‖*‖u‖) :=by gcongr;exact norm_le_pi_norm h j
      _ =_ :=by ring
  have hsum:=abs_add_le
    (β*iteratedFDeriv ℝ 2 (action n c v w) (coordinatePair n A)
      ![coordinatePair n h,coordinatePair n (Pi.single j u)])
    (iteratedFDeriv ℝ 2 haarPotential (A j) ![h j,u])
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤β)] at hsum
  have hba:=mul_le_mul_of_nonneg_left ha (by linarith : 0≤β)
  have hjb:=mul_le_mul_of_nonneg_right hβ1 (show 0≤64*Real.exp 2*‖h‖*‖u‖ by positivity)
  unfold boundaryHessianCoefficient
  nlinarith


open scoped ContDiff Topology

def scoreVarianceCoefficient : ℝ:=204011942707200*boundaryHessianCoefficient^2
lemma scoreVarianceCoefficient_pos : 0<scoreVarianceCoefficient :=by
  unfold scoreVarianceCoefficient
  exact mul_pos (by norm_num) (sq_pos_of_pos boundaryHessianCoefficient_pos)

lemma frozenScore_contDiffAt (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) {r : ℝ} (hrr : 2*r<1)
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖≤2*r)
    (j : Coordinate n) (u : Vector) (A : s → Vector) (hA : ‖A‖<1) :
    ContDiffAt ℝ 2 (fun X=>fderiv ℝ (hamiltonian n β c v w)
      (coordinatePair n (freezeCoordinates s b X)) (coordinatePair n (Pi.single j u))) A :=by
  have hn : ‖freezeCoordinates s b A‖<1 :=by
    refine (norm_freezeCoordinates_le s b A (le_max_of_le_left (norm_nonneg A))
      (le_max_left _ _) (fun l hl=>(hb l hl).trans (le_max_right _ _))).trans_lt ?_
    exact max_lt hA hrr
  have hd (l : Coordinate n) : ‖freezeCoordinates s b A l‖<Real.pi:=
    ((norm_le_pi_norm _ l).trans_lt hn).trans (by linarith [Real.two_le_pi])
  have hH:=contDiffAt_hamiltonian n β c v w (A:=coordinatePair n (freezeCoordinates s b A))
    (fun l=>hd (.inl l)) (fun l=>hd (.inr l))
  exact ((hH.fderiv_right (by simp : (2:ℕ∞ω)+1≤ω)).comp A
    ((coordinatePair n).contDiff.comp (contDiff_freezeCoordinates s b)).contDiffAt).clm_apply contDiffAt_const

lemma fderiv_frozenScore (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (s : Finset (Coordinate n))
    (b : Coordinate n → Vector) (A : s → Vector)
    (hA : ∀l,‖freezeCoordinates s b A l‖<Real.pi)
    (j : Coordinate n) (u : Vector) (h : s → Vector) :
    fderiv ℝ (fun X=>fderiv ℝ (hamiltonian n β c v w)
      (coordinatePair n (freezeCoordinates s b X)) (coordinatePair n (Pi.single j u))) A h=
        iteratedFDeriv ℝ 2 (hamiltonian n β c v w) (coordinatePair n (freezeCoordinates s b A))
          ![coordinatePair n (insertCoordinates s h),coordinatePair n (Pi.single j u)] :=by
  have hh:=((contDiffAt_hamiltonian n β c v w
    (A:=coordinatePair n (freezeCoordinates s b A)) (fun l=>hA (.inl l)) (fun l=>hA (.inr l))).fderiv_right
      (by simp : (1:ℕ∞ω)+1≤ω)).differentiableAt one_ne_zero
  have hp : HasFDerivAt (fun X=>coordinatePair n (freezeCoordinates s b X))
      ((coordinatePair n).toContinuousLinearMap.comp (insertCoordinates s)) A:=
    (coordinatePair n).toContinuousLinearMap.hasFDerivAt.comp A
      ((insertCoordinates s).hasFDerivAt.add_const (fun l=>if l∈s then 0 else b l))
  have hd:=((hh.hasFDerivAt.comp A hp).clm_apply
    (hasFDerivAt_const (coordinatePair n (Pi.single j u)) A)).fderiv
  simp only [Function.comp_apply] at hd
  rw [hd,iteratedFDeriv_two_apply]
  simp

/-- The actual two-scale boundary score has O(beta) variance. Curvature is
required only near integrated variables, with the held-coordinate contact retained. -/
theorem frozenLaw_score_variance_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (s : Finset (Coordinate n))
    (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖≤2*r)
    (hc : CurvatureAdmissible n c v w s) (j : Coordinate n) (u : Vector) :
    variance (fun A=>fderiv ℝ (hamiltonian n β c v w)
      (coordinatePair n (freezeCoordinates s b A)) (coordinatePair n (Pi.single j u)))
        (frozenLaw n β r c v w s b)≤scoreVarianceCoefficient*β*‖u‖^2 :=by
  have hβ0:=couplingThreshold_pos.trans_le hβ
  have hr1:=hrr.trans_lt chartRadius_lt_one
  let F (A : s → Vector):=fderiv ℝ (hamiltonian n β c v w)
    (coordinatePair n (freezeCoordinates s b A)) (coordinatePair n (Pi.single j u))
  have hgrad (A : s → Vector) (hA : ‖A‖≤2*r) :
      (∑i : s × Fin 3,(fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤
        (boundaryHessianCoefficient*β*‖u‖)^2 :=by
    have hs : (∑i : s × Fin 3,(fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤‖fderiv ℝ F A‖^2 :=by
      convert! sum_blockBasis_sq_le_opNorm_sq (fderiv ℝ F A) using 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 3
      ext k
      by_cases hik : k=i <;> simp [hik]
    apply hs.trans
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity [boundaryHessianCoefficient_pos])).mpr
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [boundaryHessianCoefficient_pos])
    intro h
    rw [Real.norm_eq_abs]
    dsimp only [F]
    have hn:=(norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr
    rw [fderiv_frozenScore n β c v w s b A (fun l=>
      ((norm_le_pi_norm _ l).trans (hn.trans chartRadius_le_one)).trans_lt (by linarith [Real.two_le_pi]))]
    apply (hamiltonian_hessian_coordinateSingle_bound n hβ c v w hn (insertCoordinates s h) j u).trans
    calc
      _ ≤boundaryHessianCoefficient*β*‖h‖*‖u‖ :=by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_insertCoordinates_le s h)
            (mul_nonneg boundaryHessianCoefficient_pos.le hβ0.le)) (norm_nonneg u)
      _ =_ :=by ring
  have hh:=euclideanBlock_variance_le_of_local_observable hr hr1
    (fun A=>hamiltonian n β c v w (coordinatePair n (freezeCoordinates s b A))) F
    (fun _=>(boundaryHessianCoefficient*β*‖u‖)^2)
    (contDiffAt_frozenHamiltonian n β c v w hr1 s b hb)
    (frozenScore_contDiffAt n β c v w hr1 s b hb j u) contDiff_const
    (show 0<β/204011942707200 by positivity) (by
      intro A hA h
      rw [hessian_frozenHamiltonian n β c v w hr hr1 s b hb A hA h]
      have hn : ‖coordinatePair n (freezeCoordinates s b A)‖≤chartRadius:=by
        rw [norm_coordinatePair]
        exact (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans hrr
      have hd:=hamiltonian_hessian_coercive n hβ c v w hn (coordinatePair n (insertCoordinates s h))
        (hc.bridge_insert n c v w s h) (hc.insert n c v w s h)
      simpa only [coordinatePair_energy,sum_norm_sq_insertCoordinates] using hd) (by
      intro A hA
      convert! hgrad A hA using 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 3
      ext k
      by_cases hik : k=i <;> simp [hik])
  have :=frozenLaw_probability n β hr hrr c v w s b hb
  change variance F (frozenLaw n β r c v w s b)≤
    (∫_A,(boundaryHessianCoefficient*β*‖u‖)^2 ∂frozenLaw n β r c v w s b)/(β/204011942707200) at hh
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  apply hh.trans_eq
  unfold scoreVarianceCoefficient
  field_simp [hβ0.ne']



/-- Boundary scores depend only on the actual range-ten interaction collar. -/
theorem hamiltonian_score_local (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (A B : Coordinate n → Vector)
    (hA : ∀l,‖A l‖<Real.pi) (hB : ∀l,‖B l‖<Real.pi) (j : Coordinate n) (u : Vector)
    (hne : ∀k,dist (coordinatePosition n j) (coordinatePosition n k)≤10→A k=B k) :
    fderiv ℝ (hamiltonian n β c v w) (coordinatePair n A) (coordinatePair n (Pi.single j u))=
      fderiv ℝ (hamiltonian n β c v w) (coordinatePair n B) (coordinatePair n (Pi.single j u)) :=by
  have ha : iteratedFDeriv ℝ 1 (action n c v w) (coordinatePair n A) (fun _=>coordinatePair n (Pi.single j u))=
      iteratedFDeriv ℝ 1 (action n c v w) (coordinatePair n B) (fun _=>coordinatePair n (Pi.single j u)) :=by
    rw [iteratedFDeriv_action,iteratedFDeriv_action]
    simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hj : j∈coordinateSupport n p
    · have he : plaquetteField n p (coordinatePair n A)=plaquetteField n p (coordinatePair n B) :=by
        apply plaquetteField_congr
        intro k hk
        have h:=hne k (coordinateSupport_dist_le n p hj hk)
        cases k <;> exact h
      rw [he]
    · simp only [plaquetteField_coordinateSingle_zero n p j u hj,iteratedFDeriv_one_apply,map_zero]
  suffices hh : iteratedFDeriv ℝ 1 (hamiltonian n β c v w) (coordinatePair n A) (fun _=>coordinatePair n (Pi.single j u))=
      iteratedFDeriv ℝ 1 (hamiltonian n β c v w) (coordinatePair n B) (fun _=>coordinatePair n (Pi.single j u)) by
    simpa only [iteratedFDeriv_one_apply] using hh
  rw [iteratedFDeriv_hamiltonian_coordinate n β c v w A hA 1 (fun _=>Pi.single j u),
    iteratedFDeriv_hamiltonian_coordinate n β c v w B hB 1 (fun _=>Pi.single j u),ha]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=j
  · subst k
    rw [hne j (by simp)]
  · simp only [Pi.single_eq_of_ne hk,iteratedFDeriv_one_apply,map_zero]

theorem action_hessian_coordinate_local (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (A : Coordinate n → Vector)
    (j k : Coordinate n) (u z : Vector)
    (hjk : 10<dist (coordinatePosition n j) (coordinatePosition n k)) :
    iteratedFDeriv ℝ 2 (action n c v w) (coordinatePair n A)
      ![coordinatePair n (Pi.single j u),coordinatePair n (Pi.single k z)]=0 :=by
  rw [iteratedFDeriv_action]
  simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hj : j∈coordinateSupport n p
  · have hk : k∉coordinateSupport n p:=fun hk=>not_le_of_gt hjk (coordinateSupport_dist_le n p hj hk)
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    exact plaquetteField_coordinateSingle_zero n p k z hk
  · apply ContinuousMultilinearMap.map_coord_zero _ (0:Fin 2)
    exact plaquetteField_coordinateSingle_zero n p j u hj

/-- The direct Hessian contact vanishes outside the actual interaction range. -/
theorem hamiltonian_hessian_coordinate_local (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (A : Coordinate n → Vector)
    (hA : ∀l,‖A l‖<Real.pi) (j k : Coordinate n) (u z : Vector)
    (hjk : 10<dist (coordinatePosition n j) (coordinatePosition n k)) :
    iteratedFDeriv ℝ 2 (hamiltonian n β c v w) (coordinatePair n A)
      ![coordinatePair n (Pi.single j u),coordinatePair n (Pi.single k z)]=0 :=by
  have hjk' : j≠k:=by intro he;subst k;norm_num at hjk
  have he : (fun i : Fin 2=>coordinatePair n (![Pi.single j u,Pi.single k z] i))=
      ![coordinatePair n (Pi.single j u),coordinatePair n (Pi.single k z)] :=by
    funext i
    fin_cases i <;> rfl
  have hid:=iteratedFDeriv_hamiltonian_coordinate n β c v w A hA 2 ![Pi.single j u,Pi.single k z]
  rw [he,action_hessian_coordinate_local n c v w A j k u z hjk,mul_zero,zero_add] at hid
  rw [hid]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l=j
  · subst l
    apply ContinuousMultilinearMap.map_coord_zero _ (1:Fin 2)
    change (Pi.single k z : Coordinate n → Vector) j=0
    simp only [Pi.single_eq_of_ne hjk']
  · apply ContinuousMultilinearMap.map_coord_zero _ (0:Fin 2)
    change (Pi.single j u : Coordinate n → Vector) l=0
    simp only [Pi.single_eq_of_ne hl]

/-- The same actual Hamiltonian written on the single independent-coordinate type. -/
def coordinateHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (A : Coordinate n → Vector) : ℝ:=
  hamiltonian n β c v w (coordinatePair n A)

lemma contDiffAt_coordinateHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) {A : Coordinate n → Vector}
    (hA : ∀l,‖A l‖<Real.pi) : ContDiffAt ℝ ω (coordinateHamiltonian n β c v w) A:=
  (contDiffAt_hamiltonian n β c v w (A:=coordinatePair n A)
    (fun l=>hA (.inl l)) (fun l=>hA (.inr l))).comp A (coordinatePair n).contDiff.contDiffAt

lemma fderiv_coordinateHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) {A : Coordinate n → Vector}
    (hA : ∀l,‖A l‖<Real.pi) (h : Coordinate n → Vector) :
    fderiv ℝ (coordinateHamiltonian n β c v w) A h=
      fderiv ℝ (hamiltonian n β c v w) (coordinatePair n A) (coordinatePair n h) :=by
  have hh:=((contDiffAt_hamiltonian n β c v w (A:=coordinatePair n A)
    (fun l=>hA (.inl l)) (fun l=>hA (.inr l))).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L=>L h) (hh.comp A (coordinatePair n).toContinuousLinearMap.hasFDerivAt).fderiv

lemma hessian_coordinateHamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) {A : Coordinate n → Vector}
    (hA : ‖A‖<Real.pi) (h k : Coordinate n → Vector) :
    fderiv ℝ (fderiv ℝ (coordinateHamiltonian n β c v w)) A h k=
      iteratedFDeriv ℝ 2 (hamiltonian n β c v w) (coordinatePair n A)
        ![coordinatePair n h,coordinatePair n k] :=by
  have hH : ContDiffOn ℝ 2 (hamiltonian n β c v w) (Metric.ball 0 Real.pi) :=by
    intro X hX
    have hx : ‖X‖<Real.pi:=by simpa only [Metric.mem_ball,dist_zero_right] using hX
    exact ((contDiffAt_hamiltonian n β c v w
      (fun l=>((norm_le_pi_norm X.1 l).trans (norm_fst_le X)).trans_lt hx)
      (fun l=>((norm_le_pi_norm X.2 l).trans (norm_snd_le X)).trans_lt hx)).of_le (by simp)).contDiffWithinAt
  have hp : (coordinatePair n).toContinuousLinearMap A+0∈Metric.ball 0 Real.pi:=by
    simpa only [add_zero,Metric.mem_ball,dist_zero_right,ContinuousLinearEquiv.coe_coe,norm_coordinatePair] using hA
  have he:=hessian_comp_affine_apply_on_open (hamiltonian n β c v w) (coordinatePair n).toContinuousLinearMap 0
    Metric.isOpen_ball hH A h k hp
  change fderiv ℝ (fderiv ℝ (fun B : Coordinate n → Vector=>hamiltonian n β c v w (coordinatePair n B))) A h k=_
  simpa only [add_zero,iteratedFDeriv_two_apply,
    ContinuousLinearEquiv.coe_coe,Matrix.cons_val_zero,Matrix.cons_val_one] using he



def frozenLogPartition (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (v : TreeGauge.Field n) (w : TreeGauge.Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) : ℝ:=
  -Real.log (∫A in Metric.ball (0 : s → Vector) r,
    Real.exp (-coordinateHamiltonian n β c v w (freezeCoordinates s b A)))


open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge

lemma productJacobian_coordinatePair (n : ℕ) (A : Coordinate n → Vector) :
    productJacobian A=productJacobian (coordinatePair n A).1*productJacobian (coordinatePair n A).2 :=by
  simp only [productJacobian,Fintype.prod_sum_type,coordinatePair_fst,coordinatePair_snd]

lemma coordinateHamiltonian_eq (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (A : Coordinate n → Vector) (hA : ∀l,‖A l‖<Real.pi) :
    coordinateHamiltonian n β c v w A=β*SU2WilsonSmallField.TwoScale.action n c v w (coordinatePair n A)-
      Real.log (productJacobian A) :=by
  rw [productJacobian_coordinatePair,Real.log_mul]
  · unfold coordinateHamiltonian hamiltonian
    ring
  · exact (productJacobian_pos (fun l _=>by
      simpa only [Metric.mem_ball,dist_zero_right,coordinatePair_fst] using hA (.inl l))).ne'
  · exact (productJacobian_pos (fun l _=>by
      simpa only [Metric.mem_ball,dist_zero_right,coordinatePair_snd] using hA (.inr l))).ne'


/-- The genuine two-level reference curvature is paid by the retained
second-coarse action, without any restriction on retained holonomies. -/
lemma curvatureSize_reference_le (n : ℕ) (c : CoarseConfig n)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (curvatureSize n c 1 1 p)^2≤2*SU2WilsonAssembly.ScaleTwo.plaquetteAction (lowerSite (lowerSite p.1),p.2) c :=by
  rw [curvatureSize,RelativeBackground.norm_quaternion_inv_sub_one_sq,configuration_zero,twoRelativeSection_one_one]
  simpa only [plaquetteAction_apply] using mul_le_mul_of_nonneg_left
    (plaquetteAction_twoReferenceLift_le n c p) (by norm_num : (0:ℝ)≤2)

lemma reference_holonomy_length_square_le (n : ℕ) (c : CoarseConfig n)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    length (holonomy (fun i=>configuration n c 1 1 0 (linkAt p i)))^2≤
      4*SU2WilsonAssembly.ScaleTwo.plaquetteAction (lowerSite (lowerSite p.1),p.2) c :=by
  rw [length_sq_potential,configuration_zero,twoRelativeSection_one_one]
  simpa only [plaquetteAction_apply] using mul_le_mul_of_nonneg_left
    (plaquetteAction_twoReferenceLift_le n c p) (by norm_num : (0:ℝ)≤4)

def referenceActionThreshold : ℝ:=min (curvatureRadius^2/2) ((1/6553600:ℝ)^2/4)
lemma referenceActionThreshold_pos : 0<referenceActionThreshold:=by
  unfold referenceActionThreshold
  exact lt_min (by positivity [curvatureRadius_pos]) (by norm_num)

lemma curvatureAdmissible_reference_of_action_le (n : ℕ) (c : CoarseConfig n)
    (s : Finset (Coordinate n))
    (hp : ∀p,(∃j∈s,j∈coordinateSupport n p)→
      SU2WilsonAssembly.ScaleTwo.plaquetteAction (lowerSite (lowerSite p.1),p.2) c≤referenceActionThreshold)
    (hb : ∀p : Plaquette 4 (doubleIndex n),
      (∃j∈s,dist (coordinatePosition n j) (blockPlaquetteBridge p)≤2)→
      let q:=blockPlaquetteTile p (1,1)
      SU2WilsonAssembly.ScaleTwo.plaquetteAction (lowerSite (lowerSite q.1),q.2) c≤referenceActionThreshold) :
    CurvatureAdmissible n c 1 1 s :=by
  constructor
  · intro p hps
    have h1:=curvatureSize_reference_le n c p
    have h2:=(hp p hps).trans (min_le_left _ _ : referenceActionThreshold≤curvatureRadius^2/2)
    nlinarith [curvatureRadius_pos]
  · intro p hps
    have h1:=reference_holonomy_length_square_le n c (blockPlaquetteTile p (1,1))
    have h2:=(hb p hps).trans (min_le_right _ _ : referenceActionThreshold≤(1/6553600:ℝ)^2/4)
    nlinarith


end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.TwoScale

end
