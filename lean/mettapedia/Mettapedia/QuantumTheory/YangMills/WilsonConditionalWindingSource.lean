/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalWinding
import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality

/-!
# Frozen-rate complete sources in the primitive Wilson conditional law

The complete positive winding reference is differentiated in the actual
rooted coordinates. Its spatial Hessian budget is no larger than the
previously calibrated budget. Both frozen rates are preserved exactly.
On the regular retained-field class the tilted primitive Hamiltonian has
counting reserve 3*beta*centerGap/4 and weighted reserve beta*centerGap/4.
The actual chart partition function is positive and normalizable.

These are primitive chart statements. They do not estimate a normalized
source entropy, its classical minimum shift, a generated interaction, the
conditional score variance or the large-field complement.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingSource
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonJets
open SU2WilsonAveragedRegional SU2WilsonAveragedSmallFieldVariance
open WilsonKineticReference WilsonKineticWinding
open WilsonKineticResponse (responseOrder)
open WilsonConditionalKinetic WilsonConditionalCenter
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave
open Mettapedia.Analysis.ExponentialLattice
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

open WilsonConditionalWinding WilsonConditionalReference
open SU2WilsonAveragedResolvent SU2WilsonAveragedHaarFrames

lemma pairRootSupport_distance_le (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (k h : Offset) (i : RootIndex n) (hi : i∈WilsonConditionalWinding.pairRootSupport n p k h) :
    dist (origin n 0 i) (projectLink n 1 (p.1,(0:Fin 4)))≤2*(pairCost k h:ℝ) := by
  change dist (projectLink n 1 (freeEdge n i)) (projectLink n 1 (p.1,(0:Fin 4)))≤_
  rw [←rootLink_eq_freeEdge]
  have hh:=(projectLink_dist_le n 1 _ _).trans
    (integerPairEdges_distance p k h (rootLink n i) ((WilsonConditionalWinding.mem_pairRootSupport n p k h i).mp hi))
  exact hh.trans (by nlinarith only [(Nat.cast_nonneg (pairCost k h): (0:ℝ)≤pairCost k h)])

lemma pairTerm_weighted_hessian_local (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) (η : ℝ) (o : RootIndex n)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    |iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B
      ![A,scale (fun i=>(referenceWeight η n o i)^2) A]|≤
      (9*(Real.exp (4*|η| *(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h 2))*
        (∑i∈WilsonConditionalWinding.pairRootSupport n p k h,‖scale (referenceWeight η n o) A i‖^2) := by
  let S:=WilsonConditionalWinding.pairRootSupport n p k h
  let P:=WilsonConditionalThird.projectSupport n S
  let F:=pairTerm n j V p k h
  let w:=referenceWeight η n o
  let L : ℝ:=pairCost k h
  let b:=localWeight η (origin n 0 o) (projectLink n 1 (p.1,(0:Fin 4)))
  let m:=Real.exp (-|η| *(2*L))*b
  let M:=Real.exp (|η| *(2*L))*b
  have hb : 0<b:=localWeight_pos _ _ _
  have hm : 0<m:=mul_pos (Real.exp_pos _) hb
  have hM : 0<M:=mul_pos (Real.exp_pos _) hb
  have hs (i : RootIndex n) (hi : i∈S) : m≤w i ∧ w i≤M :=
    localWeight_comparison _ _ _ (pairRootSupport_distance_le n p k h i hi)
  have hratio : M/m=Real.exp (4*|η| *L) := by
    have he : M/m=Real.exp (|η| *(2*L))/Real.exp (-|η| *(2*L)) := by
      dsimp only [M,m]
      field_simp [hb.ne',Real.exp_ne_zero]
    rw [he,←Real.exp_sub]
    congr 1
    ring
  have hprod:=project_weighted_norm_product n S A w hm hM.le hs
  rw [hratio] at hprod
  have he : F=F ∘ P := by
    funext X
    apply pairTerm_depends
    intro i hi
    change i∈S at hi
    simp only [P,WilsonConditionalThird.projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 2 F B=
      (iteratedFDeriv ℝ 2 F (P B)).compContinuousLinearMap (fun _=>P) := by
    calc
      _=iteratedFDeriv ℝ 2 (F ∘ P) B:=congrArg (fun f=>iteratedFDeriv ℝ 2 f B) he
      _=_:=P.iteratedFDeriv_comp_right (pairTerm_smooth n j V p k h) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖≤1 := by
    simp only [P,WilsonConditionalThird.projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hbound:=pairTerm_response n j V (P B) hPB p k h 2
  norm_num only [show (3:ℝ)^2=9 by norm_num] at hbound
  change |iteratedFDeriv ℝ 2 F B ![A,scale (fun i=>(w i)^2) A]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 2 F (P B)).le_opNorm
    (fun i : Fin 2=>P (![A,scale (fun i=>(w i)^2) A] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have ht:=hh.trans (mul_le_mul hbound hprod (by positivity)
    (mul_nonneg (by norm_num) (pairMajorant_nonneg _ _ _ _ _ _)))
  exact ht.trans_eq (by dsimp only [S,w,L];ring)

lemma cutoffEnergy_weighted_hessian_bound (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀i,‖B i‖≤1)
    {η : ℝ} (hηc : |η|≤centerRate) (hηg : |η|≤factorDecayRate/1024) (o : RootIndex n) :
    |fderiv ℝ (fderiv ℝ (cutoffEnergy n j K V T)) B A
      (scale (fun i=>(referenceWeight η n o i)^2) A)|≤
      referenceWeightedHessianBudget*mass (scale (referenceWeight η n o) A) := by
  let w:=referenceWeight η n o
  let C:=scale (fun i=>(w i)^2) A
  have hw:=WilsonConditionalSources.selectedEnergy_weighted_hessian_bound n V T B A hB w
    (fun i=>(localWeight_pos _ _ _).le) (referenceWeight_oscillation n hηc o)
  have hp : |∑p∈T,∑k∈K,∑h∈K,iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B ![A,C]|≤
      (54*WilsonKineticResponse.pairResponseBudget 3)*mass (scale w A) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pairTerm_weighted_hessian_local n j V B A hB η o p k h)))))).trans
    have hh:=selected_pair_mass n j K K T 2 (by norm_num) hηg
      (fun i=>‖scale w A i‖^2) (fun _=>sq_nonneg _)
    have hh':=mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤9)
    simp_rw [mul_assoc,←mul_sum]
    have heq : 9*(6*WilsonKineticResponse.pairResponseBudget (2+1)*(∑i,‖scale w A i‖^2))=
        (54*WilsonKineticResponse.pairResponseBudget 3)*mass (scale w A) := by unfold mass;ring
    simpa only [mul_assoc] using hh'.trans_eq heq
  have he (f : Tangent n→ℝ) : iteratedFDeriv ℝ 2 f B ![A,C]=fderiv ℝ (fderiv ℝ f) B A C := by
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change |fderiv ℝ (fderiv ℝ (cutoffEnergy n j K V T)) B A C|≤_
  rw [←he,cutoffEnergy_response]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,_root_.sum_apply]
  have hw' : |wilsonReserve*iteratedFDeriv ℝ 2 (WilsonConditionalSources.selectedEnergy n V T) B ![A,C]|≤
      wilsonReserve*(WilsonConditionalSources.sourceCurvatureBudget*mass (scale w A)) := by
    rw [abs_mul,abs_of_pos wilsonReserve_pos,he]
    exact mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le
  have hh:=(abs_add_le _ _).trans (add_le_add hw' hp)
  have hpair : 0≤WilsonKineticResponse.pairResponseBudget 3:=by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  have hex : 1≤Real.exp (factorDecayRate/8):=Real.one_le_exp (by positivity [factorDecayRate_pos])
  apply hh.trans
  unfold referenceWeightedHessianBudget
  have hm : 0≤mass (scale w A):=sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤54) hpair) hm,
    mul_le_mul_of_nonneg_right hex (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤54) hpair) hm)]

lemma integerEnergy_weighted_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ‖B‖<1)
    {η : ℝ} (hηc : |η|≤centerRate) (hηg : |η|≤factorDecayRate/1024) (o : RootIndex n) :
    |fderiv ℝ (fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X))) B A
      (scale (fun i=>(referenceWeight η n o i)^2) A)|≤
      referenceWeightedHessianBudget*mass (scale (referenceWeight η n o) A) := by
  have ht:=(continuous_eval_const ![A,scale (fun i=>(referenceWeight η n o i)^2) A]).tendsto _ |>.comp
    (cutoffEnergy_responses_tendsto n j V T 2 B hB)
  have hh:=ht.abs
  simp only [Function.comp_def,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  exact le_of_tendsto hh (Filter.Eventually.of_forall (fun K=>
    cutoffEnergy_weighted_hessian_bound n j K V T B A
      (fun i=>(norm_le_pi_norm B i).trans hB.le) hηc hηg o))


/-- The complete positive reference remains an explicit interaction in the
actual primitive conditional Hamiltonian. -/
def sourceHamiltonian (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (X : Tangent n) : ℝ :=
  hamiltonian n β α V X-t*β*integerEnergy j T (rootedChart n V X)

lemma chart_norm_lt_one (n : ℕ) (B : Tangent n) (hB : ∀i,‖B i‖≤calibratedRadius) : ‖B‖<1 := by
  have hn : ‖B‖≤calibratedRadius:=(pi_norm_le_iff_of_nonneg calibratedRadius_pos.le).mpr hB
  exact hn.trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/66<1))

lemma contDiffAt_sourceHamiltonian (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n)
    (hB : ‖B‖<1) : ContDiffAt ℝ 2 (sourceHamiltonian n j β α V T t) B := by
  have hB1 : B∈Metric.ball (0 : Tangent n) 1:=by
    simpa only [Metric.mem_ball,dist_zero_right] using hB
  have hH : ContDiffAt ℝ 2 (hamiltonian n β α V) B :=
    (WilsonConditionalThird.contDiffAt_hamiltonian_three n β α V B
      (fun i=>((norm_le_pi_norm B i).trans_lt hB).trans_le (by linarith only [Real.two_le_pi]))).of_le (by norm_num)
  exact hH.sub
    ((((integerEnergy_smooth n j V T).of_le (by norm_num : (2:ℕ∞ω)≤∞)) B hB1).contDiffAt
      (Metric.isOpen_ball.mem_nhds hB1) |>.const_smul (t*β))

lemma sourceHamiltonian_hessian (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B A C : Tangent n)
    (hB : ∀i,‖B i‖≤calibratedRadius) :
    fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) B A C=
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A C-
        t*β*fderiv ℝ (fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X))) B A C := by
  have hH:=contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) hB
  have hB1 : B∈Metric.ball (0 : Tangent n) 1:=by
    simpa only [Metric.mem_ball,dist_zero_right] using chart_norm_lt_one n B hB
  have hF : ContDiffAt ℝ 2 (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) B:=
    (((integerEnergy_smooth n j V T).of_le (by norm_num : (2:ℕ∞ω)≤∞)) B hB1).contDiffAt
      (Metric.isOpen_ball.mem_nhds hB1)
  have hh:=iteratedFDeriv_sub_apply hH (hF.const_smul (t*β))
  rw [iteratedFDeriv_const_smul_apply' (a:=t*β) hF] at hh
  have he:=congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,C]) hh
  have heq : sourceHamiltonian n j β α V T t=(hamiltonian n β α V)-
    (fun X : Tangent n=>(t*β) • integerEnergy j T (rootedChart n V X)) := rfl
  rw [heq]
  simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

/-- The unchanged frozen source rate pays the complete winding source
before volume, reference depth, source anchors and regular retained field. -/
theorem sourceHamiltonian_hessian_lower (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 0<β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t)
    (ht : t≤WilsonKineticResponse.sourceRate) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤calibratedRadius)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (3*β*centerGap/4)*mass A≤fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) B A A := by
  rw [sourceHamiltonian_hessian n j β α V T t B A A hB]
  have hbase:=hamiltonian_hessian_lower n hα4 hα8 hp hβ hlarge V B A hB hV
  have hE:=(abs_le.mp (integerEnergy_hessian_bound n j V T B A (chart_norm_lt_one n B hB))).2
  have htB:=(mul_le_mul_of_nonneg_right ht referenceHessianBudget_pos.le).trans frozen_rate_hessian_budget
  have hloss:=mul_le_mul_of_nonneg_left hE (mul_nonneg ht0 hβ.le)
  have hm : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hc:=mul_le_mul_of_nonneg_right htB (mul_nonneg hβ.le hm)
  nlinarith only [hbase,hloss,hc]

/-- Spatial coercivity survives the complete reference tilt. No
conditional score variance or bad-field interface is discarded. -/
theorem sourceHamiltonian_weighted_hessian (n j : ℕ) {α β p t η : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t)
    (ht : t≤WilsonKineticResponse.sourceRate)
    (hηc : |η|≤centerRate) (hηg : |η|≤factorDecayRate/1024)
    (V : Field n) (B A : Tangent n) (hB : ∀i,‖B i‖≤calibratedRadius)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (o : RootIndex n) :
    (β*centerGap/4)*mass (scale (referenceWeight η n o) A)≤
      fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) B A
        (scale (fun i=>(referenceWeight η n o i)^2) A) := by
  rw [sourceHamiltonian_hessian n j β α V T t B A _ hB]
  let w:=referenceWeight η n o
  have hw : ∀i,0≤w i:=fun i=>(localWeight_pos _ _ _).le
  have hosc:=referenceWeight_oscillation n hηc o
  have hbase:=hamiltonian_mixed_hessian n hα4 hα8 hp hβ hlarge V B A hB hV w hw hosc
  have hE:=(abs_le.mp (integerEnergy_weighted_hessian_bound n j V T B A
    (chart_norm_lt_one n B hB) hηc hηg o)).2
  have htB:=(mul_le_mul_of_nonneg_right ht referenceWeightedHessianBudget_pos.le).trans frozen_rate_weighted_hessian_budget
  have hβ0 : 0≤β:=by linarith only [hβ]
  have hloss:=mul_le_mul_of_nonneg_left hE (mul_nonneg ht0 hβ0)
  have hm : 0≤mass (scale w A):=sum_nonneg (fun _ _=>sq_nonneg _)
  have hc:=mul_le_mul_of_nonneg_right htB (mul_nonneg hβ0 hm)
  nlinarith only [hbase,hloss,hc]

lemma source_chart_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    IsProbabilityMeasure ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
      (fun X=>-sourceHamiltonian n j β α V T t X)) := by
  rw [LogConcave.volume_restrict_closedBall_eq_ball _ calibratedRadius_pos.ne']
  apply LogConcave.ball_tilted_probability _ calibratedRadius_pos
  intro X hX
  apply (contDiffAt_sourceHamiltonian n j β α V T t X ?_).continuousAt.continuousWithinAt
  have hn : ‖X‖≤calibratedRadius:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hX
  exact hn.trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/66<1))

lemma source_chart_partition_pos (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    0<∫X in Metric.closedBall (0 : Tangent n) calibratedRadius,
      Real.exp (-sourceHamiltonian n j β α V T t X) := by
  have := source_chart_probability n j β α V T t
  exact LogConcave.integral_exp_pos_of_tilted_probability _
    (fun X=>-sourceHamiltonian n j β α V T t X)


open SU2WilsonAveragedGaussianAnalytic WilsonKineticCalibration

private lemma centerRate_lower : (1:ℝ)/(10:ℝ)^30≤centerRate := by
  have hv : exponentialVolumeBound 4 1≤(10:ℝ)^5 := by
    apply (exponentialVolumeBound_upper (by norm_num : (0:ℝ)<1) (le_refl (1:ℝ))).trans
    norm_num
  have he2 : Real.exp 2≤9 := by
    have hh:=pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    simpa only [←Real.exp_nat_mul,Nat.cast_ofNat,mul_one,show (3:ℝ)^2=9 by norm_num] using hh
  have he4 : Real.exp 4≤81 := by
    have hh:=pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
    simpa only [←Real.exp_nat_mul,Nat.cast_ofNat,mul_one,show (3:ℝ)^4=81 by norm_num] using hh
  have hH : hessianUpper≤(10:ℝ)^10 := by unfold hessianUpper;nlinarith only [he2]
  have hN : neighborBudget≤(10:ℝ)^9 := by
    have hh:=mul_le_mul he4 hv ((show (0:ℝ)≤1 by norm_num).trans (exponentialVolumeBound_ge_one (by norm_num))) (by norm_num : (0:ℝ)≤81)
    unfold neighborBudget
    nlinarith only [hh]
  have hrow : rowBudget≤(10:ℝ)^20 := by
    have hh:=mul_le_mul hH hN neighborBudget_pos.le (by norm_num : (0:ℝ)≤(10:ℝ)^10)
    unfold rowBudget
    nlinarith only [hh]
  have hg : (1:ℝ)/1048704≤centerGap := by
    have hden : 0<Real.pi^2*65544:=by positivity [Real.pi_pos]
    have he : centerGap=1/(Real.pi^2*65544) := by
      norm_num [centerGap,kineticRate]
      ring
    rw [he]
    apply (le_div_iff₀ hden).mpr
    have hh:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num only [show (4:ℝ)^2=16 by norm_num] at hh
    nlinarith only [hh]
  unfold centerRate
  apply le_min (by norm_num)
  apply (le_div_iff₀ (mul_pos (by norm_num) rowBudget_pos)).mpr
  nlinarith only [hrow,hg]

private lemma factorDecayRate_upper : factorDecayRate≤(1:ℝ)/(10:ℝ)^28 := by
  have hreg : (1:ℝ)/3≤regularMajorant := by
    have he : 1≤Real.exp (1/4:ℝ):=Real.one_le_exp (by norm_num)
    unfold regularMajorant
    nlinarith only [he,Real.exp_pos (5/4:ℝ)]
  have hM : (10:ℝ)^10≤gaugeMajorant := by
    unfold gaugeMajorant
    nlinarith only [hreg]
  have hp : precisionRadius≤(1:ℝ)/(10:ℝ)^13 := by
    have hh : precisionRadius≤((1/132:ℝ)*referenceRadius)/(8*gaugeMajorant) := min_le_right _ _
    apply hh.trans
    apply (div_le_iff₀ (mul_pos (by norm_num) gaugeMajorant_pos)).mpr
    nlinarith only [hM,referenceRadius_le_eighth]
  have hf : factorRadius≤(1:ℝ)/(10:ℝ)^28 := by
    have hh : factorRadius≤wilsonReserve*precisionRadius/(8*1107296256) := min_le_right _ _
    apply hh.trans
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8*1107296256)).mpr
    unfold wilsonReserve
    nlinarith only [hp]
  unfold factorDecayRate
  apply (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
  nlinarith only [hf,Real.two_le_pi]

/-- The prescribed frozen spatial rate already fits the primitive
conditional localization range. It is not replaced by a smaller rate. -/
lemma frozenSpatialRate_admissible :
    |WilsonGaussianSourceLocality.frozenSpatialRate|≤centerRate ∧
      |WilsonGaussianSourceLocality.frozenSpatialRate|≤factorDecayRate/1024 := by
  rw [abs_of_pos WilsonGaussianSourceLocality.frozenSpatialRate_pos]
  have hg : WilsonGaussianSourceLocality.frozenSpatialRate≤factorDecayRate/1024 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  refine ⟨?_,hg⟩
  have hh:=div_le_div_of_nonneg_right factorDecayRate_upper (by norm_num : (0:ℝ)≤1024)
  exact (hg.trans hh).trans ((by norm_num : ((1:ℝ)/(10:ℝ)^28)/1024≤1/(10:ℝ)^30).trans centerRate_lower)

/-- Both frozen parameters are unchanged: sourceRate and frozenSpatialRate. -/
theorem fixed_source_weighted_hessian (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t)
    (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀i,‖B i‖≤calibratedRadius)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (o : RootIndex n) :
    (β*centerGap/4)*mass (scale (referenceWeight WilsonGaussianSourceLocality.frozenSpatialRate n o) A)≤
      fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) B A
        (scale (fun i=>(referenceWeight WilsonGaussianSourceLocality.frozenSpatialRate n o i)^2) A) :=
  sourceHamiltonian_weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht
    frozenSpatialRate_admissible.1 frozenSpatialRate_admissible.2 V B A hB hV T o

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingSource
