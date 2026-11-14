/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWindingRegionalPayment

/-!
# Complete winding-source estimates from a local physical halo

Only plaquettes in a specified halo of the changed root links need be
regular. Ordered integer connectors retain all windings. Their weighted
incidence estimate pays the remaining force by an exponential tail, at
the unchanged frozen spatial rate. Universal second responses then give
full-group increments, including antipodes.

A logarithmic halo is chosen once from the starting coupling and works
throughout its coupling window. Its cardinality is bounded by an explicit
fourth-degree polynomial times the changed support size, independently
of lattice volume and reference index.

The resulting full-Haar primitive conditional estimate retains the
nonflat retained action, root displacement and exact boundary/reference
partition ratio. No preservation of a generated prior, matching of the
completed-reference minimum, connected activity expansion or signed
contact-minus-variance reserve is inferred. The reference index is not
nonlinear integration depth.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonWindingLocality
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonAveragedRegional
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedCartanJets
open WilsonCycleSecondResponse WilsonFlatGaussianSources
open WilsonKineticReference WilsonKineticWinding WilsonConditionalWinding
open SU2WilsonAveragedClassical
open Mettapedia.Analysis.ExponentialLattice
open Mettapedia.ProbabilityTheory.LocalConvexity
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q


open WilsonWindingHaarIncrement
open WilsonKineticResponse (sourceRate sourceRate_pos)
open WilsonWindingRegionalPayment WilsonRegionalLocalCost WilsonRegionalBoundaryPayment

/-- Fine plaquettes within the specified lattice distance of changed root links. -/
def halo (n : ℕ) (R : ℝ) (S : Finset (RootIndex n)) : Finset (Plaquette 4 (doubleIndex n)) :=
  univ.filter (fun p=>∃i∈S,dist (rootLink n i) (p.1,(0:Fin 4))≤R)

lemma mem_halo (n : ℕ) (R : ℝ) (S : Finset (RootIndex n)) (p : Plaquette 4 (doubleIndex n)) :
    p∈halo n R S ↔ ∃i∈S,dist (rootLink n i) (p.1,(0:Fin 4))≤R := by
  simp only [halo,mem_filter,Finset.mem_univ,true_and]

lemma pair_translated_distance (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (k h : Offset) (i : RootIndex n) (hi : i∈pairRootSupport n p k h) :
    dist (rootLink n i) (p.1+residue (doubleIndex n) k,(0:Fin 4))≤2*(pairCost k h:ℝ) := by
  have hroot:=integerPairEdges_distance p k h (rootLink n i) ((mem_pairRootSupport n p k h i).mp hi)
  obtain ⟨W,hW,hx,hy,hnet⟩:=integerConnectorEdges_network p.1 k
  have hend:=hnet.dist_le hx hy
  apply (dist_triangle (rootLink n i) (p.1,(0:Fin 4)) _).trans
  apply (add_le_add hroot hend).trans
  dsimp only [pairCost]
  push_cast
  nlinarith only [(Nat.cast_nonneg (length k): (0:ℝ)≤length k),(Nat.cast_nonneg (length h): (0:ℝ)≤length h)]

lemma pair_translated_mem_halo (n : ℕ) {R : ℝ} (S : Finset (RootIndex n))
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) (hR : (pairCost k h:ℝ)≤R)
    (hi : ∃i∈S,i∈pairRootSupport n p k h) :
    (p.1+residue (doubleIndex n) k,p.2)∈halo n (2*R) S ∧
    (p.1+residue (doubleIndex n) h,p.2)∈halo n (2*R) S := by
  obtain ⟨i,hiS,hiP⟩:=hi
  constructor
  · exact (mem_halo n _ S _).mpr ⟨i,hiS,(pair_translated_distance n p k h i hiP).trans (by linarith)⟩
  · have hi' : i∈pairRootSupport n p h k := by
      simpa only [pairRootSupport,integerPairEdges,Finset.union_comm] using hiP
    have hcost : pairCost h k=pairCost k h := by simp only [pairCost,add_comm]
    exact (mem_halo n _ S _).mpr ⟨i,hiS,(pair_translated_distance n p h k i hi').trans (by rw [hcost];linarith)⟩

lemma contact_mem_halo (n : ℕ) {R : ℝ} (hR : 1≤R) (S : Finset (RootIndex n))
    (p : Plaquette 4 (doubleIndex n)) (hi : ∃i∈S,∃e∈support p,i∈rootSupport n e) :
    p∈halo n (2*R) S := by
  obtain ⟨i,hiS,e,he,hi⟩:=hi
  apply (mem_halo n _ S _).mpr
  refine ⟨i,hiS,?_⟩
  rw [(mem_rootSupport n e i).mp hi]
  exact (WilsonKineticLocality.support_distance_le_one p e he).trans (by linarith)

lemma chordSize_le_two {n : ℕ} (U : Field n) (p : Plaquette 4 n) : chordSize U p≤2 :=
  WilsonKineticWinding.norm_chord_le_two _

lemma pair_force_halo (n j : ℕ) (U : Field (doubleIndex n))
    {θ R η : ℝ} (hθ : 0≤θ) (hη : 0≤η) (S : Finset (RootIndex n))
    (hU : ∀p∈halo n (2*R) S,chordSize U p≤θ)
    (A : Tangent n) (hA : ∀i∉S,A i=0)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    |fderiv ℝ (pair n j U p k h) 0 A|≤
      3*(θ+2*Real.exp (-4*η*R))*
        (Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h 1)*
          (∑i∈pairRootSupport n p k h,‖A i‖) := by
  let m:=pairMajorant j p.2.1.1 p.2.1.2 k h 1
  let a:=∑i∈pairRootSupport n p k h,‖A i‖
  have hm : 0≤m := pairMajorant_nonneg _ _ _ _ _ _
  have ha : 0≤a := sum_nonneg (fun i _=>norm_nonneg (A i))
  have hexp : 1≤Real.exp (4*η*(pairCost k h:ℝ)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hglobal:=pair_force_of_chords_local n j U (by norm_num : (0:ℝ)≤2)
    p k h (chordSize_le_two U _) (chordSize_le_two U _) A
  change |fderiv ℝ (pair n j U p k h) 0 A|≤3*(θ+2*Real.exp (-4*η*R))*(Real.exp (4*η*(pairCost k h:ℝ))*m)*a
  by_cases hi : ∃i∈S,i∈pairRootSupport n p k h
  · by_cases hc : (pairCost k h:ℝ)≤R
    · obtain ⟨hk,hh⟩:=pair_translated_mem_halo n S p k h hc hi
      have hb:=pair_force_of_chords_local n j U hθ p k h (hU _ hk) (hU _ hh) A
      have he : θ≤(θ+2*Real.exp (-4*η*R))*Real.exp (4*η*(pairCost k h:ℝ)) := by
        have hγ : 0≤θ+2*Real.exp (-4*η*R) := by positivity
        nlinarith only [hexp,hθ,Real.exp_pos (-4*η*R),mul_nonneg hγ (sub_nonneg.mpr hexp)]
      exact hb.trans (by nlinarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hm ha)])
    · have hr : R≤(pairCost k h:ℝ) := le_of_lt (lt_of_not_ge hc)
      have he : 1≤Real.exp (-4*η*R)*Real.exp (4*η*(pairCost k h:ℝ)) := by
        rw [←Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hr hη])
      have hb : 2≤(θ+2*Real.exp (-4*η*R))*Real.exp (4*η*(pairCost k h:ℝ)) := by
        nlinarith only [he,mul_nonneg hθ (Real.exp_pos (4*η*(pairCost k h:ℝ))).le]
      exact hglobal.trans (by nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hm ha)])
  · have hz : a=0 := by
      apply sum_eq_zero
      intro i hip
      have hn : i∉S := fun his=>hi ⟨i,his,hip⟩
      simp only [hA i hn,norm_zero]
    change |fderiv ℝ (pair n j U p k h) 0 A|≤3*2*m*a at hglobal
    simpa only [hz,mul_zero] using hglobal

lemma energy_force_halo (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (S : Finset (RootIndex n)) (hU : ∀p∈halo n (2*R) S,chordSize U p≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n)
    (hA : ∀i∉S,A i=0) :
    |fderiv ℝ (energy n j U T) 0 A|≤WilsonConditionalReference.referenceForceBudget*(θ+2*Real.exp (-4*η*R))*(∑i,‖A i‖) := by
  have ht : Tendsto (fun K : Finset Offset=>∑p∈T,∑k∈K,∑h∈K,
      fderiv ℝ (pair n j U p k h) 0 A) atTop
        (𝓝 (∑p∈T,∑'a : Offset×Offset,fderiv ℝ (pair n j U p a.1 a.2) 0 A)) := by
    apply tendsto_finsetSum
    intro p _
    have hs := (summable_pair_response_zero n j U p 1).hasSum
    have hh := ((continuous_eval_const ![A]).tendsto _).comp
      (hs.comp (Filter.tendsto_finsetProd_atTop.comp Filter.tendsto_atTop_diagonal))
    simpa only [Function.comp_def,_root_.sum_apply,Finset.sum_product,
      ContinuousMultilinearMap.tsum_eval (summable_pair_response_zero n j U p 1),
      iteratedFDeriv_one_apply,Matrix.cons_val_zero] using hh
  have hp : |∑p∈T,∑'a : Offset×Offset,fderiv ℝ (pair n j U p a.1 a.2) 0 A|≤
      (18*WilsonKineticResponse.pairResponseBudget 2)*(θ+2*Real.exp (-4*η*R))*(∑i,‖A i‖) := by
    apply le_of_tendsto ht.abs (Filter.Eventually.of_forall (fun K=>?_))
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pair_force_halo n j U hθ hη S hU A hA p k h)))))).trans
    have hm:=selected_pair_mass n j K K T 1 (by norm_num) (η:=η)
      hηmax (fun i=>‖A i‖) (fun _=>norm_nonneg _)
    have hh:=mul_le_mul_of_nonneg_left hm (show 0≤3*(θ+2*Real.exp (-4*η*R)) by positivity)
    convert! hh using 1
    · simp only [mul_sum,mul_assoc]
    · ring
  have hd:=congrArg (fun L : (SU2WilsonAveragedRooted.Tangent n) [×1]→L[ℝ] ℝ=>L ![A])
    (energy_response_zero n j U T 1)
  simp only [_root_.add_apply,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    ContinuousMultilinearMap.tsum_eval (summable_pair_response_zero n j U _ 1),
    iteratedFDeriv_one_apply,Matrix.cons_val_zero] at hd
  rw [hd]
  have hw : |wilsonReserve*fderiv ℝ (selected n U T) 0 A|≤wilsonReserve*(18*(θ+2*Real.exp (-4*η*R))*(∑i,‖A i‖)) := by
    have hb:=selected_force_supported n U hθ T S A hA
      (fun p hp=>hU p (contact_mem_halo n hR S p hp))
    have hw0 : |wilsonReserve*fderiv ℝ (selected n U T) 0 A|≤wilsonReserve*(18*θ*(∑i,‖A i‖)) := by
      simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using
        mul_le_mul_of_nonneg_left hb wilsonReserve_pos.le
    apply hw0.trans
    apply mul_le_mul_of_nonneg_left _ wilsonReserve_pos.le
    have he : θ≤θ+2*Real.exp (-4*η*R) := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤18))
      (sum_nonneg (fun i (_ : i∈(univ : Finset (RootIndex n)))=>norm_nonneg (A i)))
  exact ((abs_add_le _ _).trans (add_le_add hw hp)).trans_eq (by
    unfold WilsonConditionalReference.referenceForceBudget
    ring)


lemma cutoff_force_halo (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (S : Finset (RootIndex n)) (hU : ∀p∈halo n (2*R) S,chordSize U p≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n)
    (hA : ∀i∉S,A i=0) :
    |fderiv ℝ (cutoff n j K U T) 0 A|≤WilsonConditionalReference.referenceForceBudget*(θ+2*Real.exp (-4*η*R))*(∑i,‖A i‖) := by
  have hp : |∑p∈T,∑k∈K,∑h∈K,fderiv ℝ (pair n j U p k h) 0 A|≤
      (18*WilsonKineticResponse.pairResponseBudget 2)*(θ+2*Real.exp (-4*η*R))*(∑i,‖A i‖) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pair_force_halo n j U hθ hη S hU A hA p k h)))))).trans
    have hm:=selected_pair_mass n j K K T 1 (by norm_num) (η:=η)
      hηmax (fun i=>‖A i‖) (fun _=>norm_nonneg _)
    have hh:=mul_le_mul_of_nonneg_left hm (show 0≤3*(θ+2*Real.exp (-4*η*R)) by positivity)
    convert! hh using 1
    · simp only [mul_sum,mul_assoc]
    · ring
  rw [cutoff_fderiv]
  have hw : |wilsonReserve*fderiv ℝ (selected n U T) 0 A|≤wilsonReserve*(18*(θ+2*Real.exp (-4*η*R))*(∑i,‖A i‖)) := by
    have hb:=selected_force_supported n U hθ T S A hA
      (fun p hp=>hU p (contact_mem_halo n hR S p hp))
    have hw0 : |wilsonReserve*fderiv ℝ (selected n U T) 0 A|≤wilsonReserve*(18*θ*(∑i,‖A i‖)) := by
      simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using
        mul_le_mul_of_nonneg_left hb wilsonReserve_pos.le
    apply hw0.trans
    apply mul_le_mul_of_nonneg_left _ wilsonReserve_pos.le
    have he : θ≤θ+2*Real.exp (-4*η*R) := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤18))
      (sum_nonneg (fun i (_ : i∈(univ : Finset (RootIndex n)))=>norm_nonneg (A i)))
  exact ((abs_add_le _ _).trans (add_le_add hw hp)).trans_eq (by
    unfold WilsonConditionalReference.referenceForceBudget
    ring)
lemma energy_increment_halo (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (S : Finset (RootIndex n)) (hU : ∀p∈halo n (2*R) S,chordSize U p≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (hA : ∀i∉S,A i=0) :
    |integerEnergy j T (field n U A)-integerEnergy j T U|≤
      WilsonConditionalReference.referenceForceBudget*(θ+2*Real.exp (-4*η*R))*(∑i,‖A i‖)+
        (WilsonConditionalReference.referenceHessianBudget/2)*mass A :=
  energy_increment_of_cutoff_force n j U T A _
    (fun K=>cutoff_force_halo n j K U hθ hR hη hηmax S hU T A hA)

lemma energy_increment_supported_halo (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (A : SU2WilsonAveragedRooted.Tangent n) (hA : ∀i∉S,A i=0)
    (hU : ∀p∈halo n (2*R) S,chordSize U p≤θ) :
    |integerEnergy j T (field n U A)-integerEnergy j T U|≤
      WilsonConditionalReference.referenceHessianBudget*(mass A+((θ+2*Real.exp (-4*η*R))^2/2)*(S.card:ℝ)) := by
  let ζ:=θ+2*Real.exp (-4*η*R)
  have hζ : 0≤ζ := by positivity
  have hsum : (∑i,‖A i‖)=∑i∈S,‖A i‖ := by
    apply (sum_subset (subset_univ S) (fun i _ hi=>by simp only [hA i hi,norm_zero])).symm
  have hmass : mass A=∑i∈S,‖A i‖^2 := by
    apply (sum_subset (subset_univ S) (fun i _ hi=>by simp only [hA i hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0)])).symm
  have hY : ζ*(∑i,‖A i‖)≤(mass A+ζ^2*(S.card:ℝ))/2 := by
    rw [hsum,hmass,mul_sum]
    calc
      _≤∑i∈S,(‖A i‖^2+ζ^2)/2 := sum_le_sum (fun i _=>by nlinarith only [sq_nonneg (‖A i‖-ζ)])
      _=_ := by rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul];ring
  have hf:=mul_le_mul_of_nonneg_right WilsonConditionalReference.referenceForceBudget_le
    (mul_nonneg hζ (sum_nonneg (fun i (_ : i∈(univ : Finset (RootIndex n)))=>norm_nonneg (A i))))
  have hF : WilsonConditionalReference.referenceForceBudget*ζ*(∑i,‖A i‖)≤
      WilsonConditionalReference.referenceHessianBudget*((mass A+ζ^2*(S.card:ℝ))/2) := by
    have hf' : WilsonConditionalReference.referenceForceBudget*ζ*(∑i,‖A i‖)≤
        WilsonConditionalReference.referenceHessianBudget*(ζ*(∑i,‖A i‖)) := by
      simpa only [mul_assoc] using hf
    exact hf'.trans (mul_le_mul_of_nonneg_left hY WilsonConditionalReference.referenceHessianBudget_pos.le)
  have he:=energy_increment_halo n j U hθ hR hη hηmax S hU T A hA
  nlinarith only [he,hF]

lemma source_increment_halo (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (A : SU2WilsonAveragedRooted.Tangent n) (hA : ∀i∉S,A i=0) (hπ : ∀i∈S,‖A i‖≤Real.pi)
    (hU : ∀p∈halo n (2*R) S,chordSize U p≤θ) :
    sourceRate*|integerEnergy j T (WilsonWindingHaarIncrement.field n U A)-integerEnergy j T U|≤
      (8/1000000000:ℝ)*(∑i∈S,potential (expChart (A i)))+
        (1/2000000000:ℝ)*(θ+2*Real.exp (-4*η*R))^2*(S.card:ℝ) := by
  have hm0 : 0≤Mettapedia.ProbabilityTheory.LocalConvexity.mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hmass : Mettapedia.ProbabilityTheory.LocalConvexity.mass A≤8*(∑i∈S,potential (expChart (A i))) := by
    have he : Mettapedia.ProbabilityTheory.LocalConvexity.mass A=∑i∈S,‖A i‖^2 := by
      apply (sum_subset (subset_univ S) (fun i _ hi=>by simp only [hA i hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0)])).symm
    rw [he,mul_sum]
    apply sum_le_sum
    intro i hi
    have hh:=SU2HaarLaplace.potential_expChart_lower (hπ i hi)
    have hπ2 : Real.pi^2≤16:=by nlinarith only [Real.pi_le_four,Real.pi_pos]
    have hp0:=(potential_bounds (expChart (A i))).1
    have hh':=mul_le_mul_of_nonneg_left hh (sq_nonneg Real.pi)
    have heq : Real.pi^2*(2/Real.pi^2*‖A i‖^2)=2*‖A i‖^2 := by field_simp
    rw [heq] at hh'
    nlinarith only [hh',hπ2,hp0]
  have hI:=mul_le_mul_of_nonneg_left
    (energy_increment_supported_halo n j U hθ hR hη hηmax T S A hA hU) sourceRate_pos.le
  have hB:=mul_le_mul_of_nonneg_right WilsonWindingRegionalPayment.frozen_rate_hessian_nanobudget
    (show 0≤Mettapedia.ProbabilityTheory.LocalConvexity.mass A+((θ+2*Real.exp (-4*η*R))^2/2)*(S.card:ℝ) by positivity [hm0])
  have hI' : sourceRate*|integerEnergy j T (WilsonWindingHaarIncrement.field n U A)-integerEnergy j T U|≤
      (1/1000000000:ℝ)*(Mettapedia.ProbabilityTheory.LocalConvexity.mass A+((θ+2*Real.exp (-4*η*R))^2/2)*(S.card:ℝ)) :=
    hI.trans (by simpa only [mul_assoc] using hB)
  nlinarith only [hI',hmass]

lemma background_source_increment_halo (n j : ℕ) (V : Field n) (ξ : RootConfig n) {θ : ℝ} (hθ : 0≤θ)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (hξ : ∀p∈halo n (2*R) S,chordSize (rootedSection n V ξ) p≤θ)
    (u : RootConfig n) (hu : ∀i∉S,u i=ξ i) :
    sourceRate*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ)|≤
      (16/1000000000:ℝ)*(∑i∈S,potential (u i))+
      (16/1000000000:ℝ)*(∑i∈S,potential (ξ i))+(1/2000000000:ℝ)*(θ+2*Real.exp (-4*η*R))^2*(S.card:ℝ) := by
  let v : RootConfig n:=fun i=>u i*(ξ i)⁻¹
  have hv : ∀i∉S,v i=1 := by intro i hi;dsimp only [v];rw [hu i hi,mul_inv_cancel]
  obtain ⟨A,hA,hπ,he⟩:=WilsonWindingHaarIncrement.exists_root_log n S v hv
  have hh:=source_increment_halo n j (rootedSection n V ξ) hθ hR hη hηmax T S A hA (fun i _=>hπ i) hξ
  have hfield : WilsonWindingHaarIncrement.field n (rootedSection n V ξ) A=rootedSection n V u := by
    rw [WilsonWindingHaarIncrement.field_eq_rootedSection]
    congr 1
    funext i
    simp only [WilsonWindingHaarIncrement.rotateRoot,he,v,mul_assoc,inv_mul_cancel,mul_one]
  rw [hfield] at hh
  have hsum : (∑i∈S,potential (expChart (A i)))≤2*(∑i∈S,potential (u i))+2*(∑i∈S,potential (ξ i)) := by
    simp_rw [he]
    exact (sum_le_sum (fun i _=>potential_relative_le (u i) (ξ i))).trans_eq (by
      simp only [mul_add,sum_add_distrib,←mul_sum])
  nlinarith only [hh,hsum]

lemma background_sourced_bad_cost_halo (n j : ℕ) {β α θ θb : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hθ : 0≤θ) (hθb : 0<θb)
    (V : Field n) (ξ : RootConfig n)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (hξ : ∀p∈halo n (2*R) S,chordSize (rootedSection n V ξ) p≤θ)
    (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) (hu : ∀i∉S,u i=ξ i)
    (hbad : WilsonFieldPartition.badMask θb B (rootedSection n V u)≠0) :
    (β/(4*25231360))*(∑i∈S,potential (u i))+(β/32)*θb^2*(B.card:ℝ)≤
      localCost β α V S B u-
        sourceRate*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ))+
        (16*β/1000000000)*(∑i∈S,potential (ξ i))+(β/2000000000)*(θ+2*Real.exp (-4*η*R))^2*(S.card:ℝ) := by
  have hs:=mul_le_mul_of_nonneg_left
    (background_source_increment_halo n j V ξ hθ hR hη hηmax T S hξ u hu) hβ
  have hc0:=localCost_nonneg hβ (show 0≤α by linarith) V S B u
  have hc1:=localCost_coercive hβ hα V S B u
  have hsrc : sourceRate*β*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ)|≤
      (1/2:ℝ)*localCost β α V S B u+
      (16*β/1000000000)*(∑i∈S,potential (ξ i))+
      (β/2000000000)*(θ+2*Real.exp (-4*η*R))^2*(S.card:ℝ) := by
    nlinarith only [hs,hc0,hc1]
  have hc:=localCost_coercive hβ hα V S B u
  have ha:=localCost_action hβ (show 0≤α by linarith) V S B u
  have hw:=mul_le_mul_of_nonneg_left (badMask_localAction hθb S B (rootedSection n V u) hbad) hβ
  have hsign:=mul_le_mul_of_nonneg_left
    (le_abs_self (integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ)))
    (mul_nonneg sourceRate_pos.le hβ)
  nlinarith only [hsrc,hc,ha,hw,hsign]

lemma actual_background_source_bad_halo (n j : ℕ) {β α θ θb : ℝ} (hβ : 0<β)
    (hα : 4≤α) (hα8 : α≤8) (hθ : 0≤θ) (hθb : 0<θb)
    (V : Field n) (ξ : RootConfig n)
    {R η : ℝ} (hR : 1≤R) (hη : 0≤η) (hηmax : η≤factorDecayRate/1024)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (hξ : ∀p∈halo n (2*R) S,chordSize (rootedSection n V ξ) p≤θ)
    (B : Finset (Site 4 (doubleIndex n))) :
    (localPartition β α V S B ξ/localPartition β α V S B 1)*
      ((∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V ξ)))*boundaryBadMask θb B V S ξ u*
        WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
        WilsonRegionalBoundaryPayment.boundaryPartition β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ)≤
    Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+
      ((16*β/1000000000)*(∑i∈S,potential (ξ i))+(β/2000000000)*(θ+2*Real.exp (-4*η*R))^2*(S.card:ℝ))-
        (β/32)*θb^2*(B.card:ℝ)) := by
  rw [local_ratio_actual β α V S B ξ
    (fun u : S→SU2=>Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V ξ)))*boundaryBadMask θb B V S ξ u)]
  let F : C(S→SU2,ℝ):=⟨fun u=>sourceRate*β*
    (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
      integerEnergy j T (rootedSection n V ξ)),by
        have hup:=WilsonPinnedIntegral.continuous_updateFinset ξ S
        fun_prop⟩
  apply local_bad_of_debit hβ hα hα8 V S B ξ F
    ((16*β/1000000000)*(∑i∈S,potential (ξ i))+
      (β/2000000000)*(θ+2*Real.exp (-4*η*R))^2*(S.card:ℝ))
    ((β/32)*θb^2*(B.card:ℝ))
  intro u hbad
  have hu : ∀i∉S,Function.updateFinset ξ S u i=ξ i := by
    intro i hi
    simp only [Function.updateFinset,dite_eq_right hi]
  have hh:=background_sourced_bad_cost_halo n j hβ.le hα hθ hθb V ξ hR hη hηmax T S hξ B _ hu hbad
  rw [selected_mass_update] at hh
  simpa only [F,ContinuousMap.coe_mk,add_assoc] using hh


lemma halo_card (n : ℕ) {R : ℝ} (hR : 0≤R) (S : Finset (RootIndex n)) :
    ((halo n R S).card:ℝ)≤(S.card:ℝ)*(Real.exp 1*24*(16*(R+1))^4) := by
  let W:=WilsonPatchGeometry.ballFamily R (S.image (rootLink n))
  let f : Plaquette 4 (doubleIndex n)→Link 4 (doubleIndex n)×Plane 4 :=fun p=>((p.1,0),p.2)
  have hmap (p : Plaquette 4 (doubleIndex n)) (hp : p∈halo n R S) :
      f p∈W×ˢ(univ : Finset (Plane 4)) := by
    obtain ⟨i,hi,hd⟩:=(mem_halo n R S p).mp hp
    apply mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    apply mem_biUnion.mpr
    refine ⟨rootLink n i,mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
    exact mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
  have hinj : Function.Injective f := by
    intro p q h
    have hx:=congrArg (fun z : Link 4 (doubleIndex n)×Plane 4=>z.1.1) h
    have hp:=congrArg (fun z : Link 4 (doubleIndex n)×Plane 4=>z.2) h
    exact Prod.ext hx hp
  have hc : (halo n R S).card≤(W×ˢ(univ : Finset (Plane 4))).card :=
    card_le_card_of_injOn f hmap hinj.injOn
  have hp : (univ : Finset (Plane 4)).card=6 := by decide
  have hw:=WilsonReferenceBoundaryLocality.card_ballFamily_polynomial hR (S.image (rootLink n))
  have hS : (S.image (rootLink n)).card=S.card := card_image_of_injective S (rootLink_injective n)
  rw [hS] at hw
  have hc' : ((halo n R S).card:ℝ)≤(W.card:ℝ)*6 := by
    exact_mod_cast (by simpa only [card_product,hp] using hc)
  nlinarith only [hc',hw]

lemma frozen_rate_le_pair : WilsonGaussianSourceLocality.frozenSpatialRate≤factorDecayRate/1024 := by
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

/-- One radius is fixed for the entire coupling window. -/
def thermalRadius (β₀ : ℝ) : ℝ :=
  max 1 (Real.log β₀/(8*WilsonGaussianSourceLocality.frozenSpatialRate))

lemma thermalRadius_ge_one (β₀ : ℝ) : 1≤thermalRadius β₀ := le_max_left _ _

lemma thermalRadius_logarithmic {β₀ : ℝ} (hβ₀ : 1≤β₀) :
    thermalRadius β₀≤(1+1/(8*WilsonGaussianSourceLocality.frozenSpatialRate))*(1+Real.log β₀) := by
  have hη:=WilsonGaussianSourceLocality.frozenSpatialRate_pos
  have hl:=Real.log_nonneg hβ₀
  unfold thermalRadius
  apply max_le
  · have hdiv : 0≤1/(8*WilsonGaussianSourceLocality.frozenSpatialRate) := by positivity
    nlinarith only [hl,hdiv,mul_nonneg hdiv hl]
  · have hdiv : 0≤1/(8*WilsonGaussianSourceLocality.frozenSpatialRate) := by positivity
    simp only [div_eq_mul_inv,one_mul] at hdiv ⊢
    nlinarith only [hl,hdiv]

lemma thermalRadius_tail {β₀ : ℝ} (hβ₀ : 1≤β₀) :
    β₀*Real.exp (-8*WilsonGaussianSourceLocality.frozenSpatialRate*thermalRadius β₀)≤1 := by
  have hη:=WilsonGaussianSourceLocality.frozenSpatialRate_pos
  have hb : 0<β₀ := lt_of_lt_of_le zero_lt_one hβ₀
  have hr := le_max_right (1:ℝ) (Real.log β₀/(8*WilsonGaussianSourceLocality.frozenSpatialRate))
  have hl : Real.log β₀≤8*WilsonGaussianSourceLocality.frozenSpatialRate*thermalRadius β₀ := by
    simpa only [thermalRadius,mul_comm] using
      (div_le_iff₀ (by positivity : 0<8*WilsonGaussianSourceLocality.frozenSpatialRate)).mp hr
  calc
    _=Real.exp (Real.log β₀-8*WilsonGaussianSourceLocality.frozenSpatialRate*thermalRadius β₀) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hb]
      congr 1
      ring
    _≤1 := Real.exp_le_one_iff.mpr (by linarith)

lemma thermal_effective_cutoff {β₀ β p θ : ℝ} (hβ₀ : 1≤β₀) (hβ : 0≤β) (hβmax : β≤β₀)
    (hθ : β*θ^2≤p^2) :
    β*(θ+2*Real.exp (-4*WilsonGaussianSourceLocality.frozenSpatialRate*thermalRadius β₀))^2≤2*p^2+8 := by
  let δ:=Real.exp (-4*WilsonGaussianSourceLocality.frozenSpatialRate*thermalRadius β₀)
  have hδ : δ^2=Real.exp (-8*WilsonGaussianSourceLocality.frozenSpatialRate*thermalRadius β₀) := by
    dsimp only [δ]
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have ht : β*δ^2≤1 := by
    rw [hδ]
    exact (mul_le_mul_of_nonneg_right hβmax (Real.exp_pos _).le).trans (thermalRadius_tail hβ₀)
  have hs:=mul_nonneg hβ (sq_nonneg (θ-2*δ))
  change β*(θ+2*δ)^2≤2*p^2+8
  nlinarith only [hθ,ht,hs]

lemma thermal_cutoff_debit {β₀ β p : ℝ} (hβ₀ : 1≤β₀) (hβ : 0<β) (hβmax : β≤β₀) :
    (β/2000000000)*(p/Real.sqrt β+
      2*Real.exp (-4*WilsonGaussianSourceLocality.frozenSpatialRate*thermalRadius β₀))^2≤
      (p^2+4)/1000000000 := by
  have hsq : β*(p/Real.sqrt β)^2=p^2 := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  have hh:=thermal_effective_cutoff hβ₀ hβ.le hβmax hsq.le
  nlinarith only [hh]


/-- Local physical regularity suffices; all background normalization costs stay explicit. -/
lemma thermal_actual_source_bad_halo (n j : ℕ) {β₀ β α p r : ℝ}
    (hβ₀ : 1≤β₀) (hβ : 0<β) (hβmax : β≤β₀) (hα : 4≤α) (hα8 : α≤8)
    (hp : 0≤p) (hr : 0<r) (V : Field n) (ξ : RootConfig n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (hξ : ∀z∈halo n (2*thermalRadius β₀) S,chordSize (rootedSection n V ξ) z≤p/Real.sqrt β)
    (B : Finset (Site 4 (doubleIndex n))) :
    (localPartition β α V S B ξ/localPartition β α V S B 1)*
      ((∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V ξ)))*boundaryBadMask (r/Real.sqrt β) B V S ξ u*
        boundaryWeight β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
        boundaryPartition β (α*β) (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ)≤
    Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+
      (16*β/1000000000)*(∑i∈S,potential (ξ i))+
      ((p^2+4)/1000000000)*(S.card:ℝ)-(r^2/32)*(B.card:ℝ)) := by
  have hh:=actual_background_source_bad_halo n j hβ hα hα8
    (div_nonneg hp (Real.sqrt_nonneg β)) (div_pos hr (Real.sqrt_pos.mpr hβ))
    V ξ (thermalRadius_ge_one β₀) WilsonGaussianSourceLocality.frozenSpatialRate_pos.le
    frozen_rate_le_pair T S hξ B
  apply hh.trans
  apply Real.exp_le_exp.mpr
  have hc:=mul_le_mul_of_nonneg_right (thermal_cutoff_debit (p:=p) hβ₀ hβ hβmax)
    (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  have hsq : β*(r/Real.sqrt β)^2=r^2 := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  nlinarith only [hc,hsq]


end Mettapedia.QuantumTheory.YangMills.WilsonWindingLocality
