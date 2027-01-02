/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalWinding
import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceTruncation

/-!
# Frozen-rate complete sources in the primitive Wilson conditional law

The complete positive winding reference is differentiated in the actual
rooted coordinates. Its spatial Hessian budget is no larger than the
previously calibrated budget. Both frozen rates are preserved exactly.
On the regular retained-field class the tilted primitive Hamiltonian has
counting reserve 3*beta*centerGap/4 and weighted reserve beta*centerGap/4.
The actual chart partition function is positive and normalizable.

At the literal frozen spatial rate, the source's true minimizing field
lies in the chart interior above an explicit thermal threshold. Its local
second moments and compact-boundary score have volume-independent budgets.
The sourced and unsourced minima are not identified. These are primitive
chart statements; generated interactions, the full-Haar score variance and
local bad-field interfaces require separate estimates.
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

/-- Both physical free links lie in the same winding network.
Projecting the network cannot increase their distance. -/
lemma pairRootSupport_diameter_le (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (k h : Offset) (i l : RootIndex n)
    (hi : i ∈ WilsonConditionalWinding.pairRootSupport n p k h)
    (hl : l ∈ WilsonConditionalWinding.pairRootSupport n p k h) :
    dist (origin n 0 i) (origin n 0 l) ≤ (pairCost k h : ℝ) := by
  obtain ⟨S,hS,_,hT⟩ := integerPairEdges_network p k h
  change dist (projectLink n 1 (freeEdge n i)) (projectLink n 1 (freeEdge n l)) ≤ _
  simp only [←rootLink_eq_freeEdge]
  exact (projectLink_dist_le n 1 _ _).trans
    (hT.dist_le (hS ((mem_pairRootSupport n p k h i).mp hi)) (hS ((mem_pairRootSupport n p k h l).mp hl)))

private lemma pairTerm_weighted_hessian_local_range (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) (w : RootIndex n → ℝ)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hs : ∀ i ∈ WilsonConditionalWinding.pairRootSupport n p k h,m≤w i ∧ w i≤M) :
    |iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B ![A,scale (fun i=>(w i)^2) A]|≤
      (9*(M/m*pairMajorant j p.2.1.1 p.2.1.2 k h 2))*
        (∑i∈WilsonConditionalWinding.pairRootSupport n p k h,‖scale w A i‖^2) := by
  let S:=WilsonConditionalWinding.pairRootSupport n p k h
  let P:=WilsonConditionalThird.projectSupport n S
  let F:=pairTerm n j V p k h
  have hprod := project_weighted_norm_product n S A w hm hM hs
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
  exact ht.trans_eq (by ring)

lemma pairTerm_weighted_hessian_local (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) (η : ℝ) (o : RootIndex n)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    |iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B
      ![A,scale (fun i=>(referenceWeight η n o i)^2) A]|≤
      (9*(Real.exp (4*|η| *(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h 2))*
        (∑i∈WilsonConditionalWinding.pairRootSupport n p k h,‖scale (referenceWeight η n o) A i‖^2) := by
  let b:=localWeight η (origin n 0 o) (projectLink n 1 (p.1,(0:Fin 4)))
  let m:=Real.exp (-|η| *(2*(pairCost k h:ℝ)))*b
  let M:=Real.exp (|η| *(2*(pairCost k h:ℝ)))*b
  have hb : 0<b:=localWeight_pos _ _ _
  have hm : 0<m:=mul_pos (Real.exp_pos _) hb
  have hM : 0<M:=mul_pos (Real.exp_pos _) hb
  have hs (i) (hi : i∈WilsonConditionalWinding.pairRootSupport n p k h) :
      m≤referenceWeight η n o i ∧ referenceWeight η n o i≤M :=
    localWeight_comparison _ _ _ (pairRootSupport_distance_le n p k h i hi)
  have hratio : M/m=Real.exp (4*|η| *(pairCost k h:ℝ)) := by
    have he : M/m=Real.exp (|η| *(2*(pairCost k h:ℝ)))/
        Real.exp (-|η| *(2*(pairCost k h:ℝ))) := by
      dsimp only [M,m]
      field_simp [hb.ne',Real.exp_ne_zero]
    rw [he,←Real.exp_sub]
    congr 1
    ring
  exact hratio ▸ pairTerm_weighted_hessian_local_range n j V B A hB
    (referenceWeight η n o) p k h hm hM.le hs

/-- A weight with a bounded ratio on a winding support is charged just
one support diameter. The bound uses the actual minimum of the weights. -/
lemma pairTerm_weighted_hessian_local_ratio (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤1) (w : RootIndex n → ℝ) (hw : ∀ i, 0 < w i)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) (a : ℝ)
    (hweight : ∀ i l, w i ≤ Real.exp (a*dist (origin n 0 i) (origin n 0 l))*w l)
    (ha : 0 ≤ a) :
    |iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B ![A,scale (fun i=>(w i)^2) A]|≤
      (9*(Real.exp (a*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h 2))*
        (∑i∈WilsonConditionalWinding.pairRootSupport n p k h,‖scale w A i‖^2) := by
  let S := WilsonConditionalWinding.pairRootSupport n p k h
  let q := Real.exp (a*(pairCost k h:ℝ))
  obtain ⟨m,hm,hS⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i∈S, m ≤ w i ∧ w i ≤ q*m := by
    by_cases hS : S.Nonempty
    · obtain ⟨l,hl,hmin⟩ := S.exists_min_image w hS
      refine ⟨w l,hw l,fun i hi => ⟨hmin i hi,(hweight i l).trans ?_⟩⟩
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pairRootSupport_diameter_le n p k h i l hi hl) ha))
        (hw l).le
    · exact ⟨1,one_pos,fun i hi => False.elim (hS ⟨i,hi⟩)⟩
  have ht := pairTerm_weighted_hessian_local_range n j V B A hB w p k h hm
    (mul_nonneg (Real.exp_nonneg _) hm.le) hS
  simpa only [mul_div_cancel_right₀ _ hm.ne',q] using ht

lemma cutoffEnergy_weighted_hessian_bound_ratio (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀i,‖B i‖≤1)
    (w : RootIndex n → ℝ) (hw : ∀ i, 0 < w i)
    {a : ℝ} (ha : 0 ≤ a) (haw : a ≤ factorDecayRate/32)
    (hweight : ∀ i l, w i ≤ Real.exp (a*dist (origin n 0 i) (origin n 0 l))*w l)
    (hosc : ∀ i l,dist (origin n 0 i) (origin n 0 l) ≤ 4 → |w i-w l| ≤ (8*centerRate)*w l) :
    |fderiv ℝ (fderiv ℝ (cutoffEnergy n j K V T)) B A
      (scale (fun i=>(w i)^2) A)|≤
      referenceWeightedHessianBudget*mass (scale w A) := by
  let C:=scale (fun i=>(w i)^2) A
  have hWilson:=WilsonConditionalSources.selectedEnergy_weighted_hessian_bound n V T B A hB w
    (fun i=>(hw i).le) hosc
  have hp : |∑p∈T,∑k∈K,∑h∈K,iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B ![A,C]|≤
      (54*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 3)*mass (scale w A) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pairTerm_weighted_hessian_local_ratio n j V B A hB w hw p k h a hweight ha)))))).trans
    have hh:=selected_pair_mass_wide n j K K T 2 (by norm_num)
      (η:=a/4) (by linarith only [haw])
      (fun i=>‖scale w A i‖^2) (fun _=>sq_nonneg _)
    rw [show 4*(a/4)=a by ring] at hh
    have hh':=mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤9)
    simp_rw [mul_assoc,←mul_sum]
    have heq : 9*(6*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget (2+1)*
        (∑i,‖scale w A i‖^2))=
        (54*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 3)*mass (scale w A) := by unfold mass;ring
    simpa only [mul_assoc] using hh'.trans_eq heq
  have he (f : Tangent n→ℝ) : iteratedFDeriv ℝ 2 f B ![A,C]=fderiv ℝ (fderiv ℝ f) B A C := by
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change |fderiv ℝ (fderiv ℝ (cutoffEnergy n j K V T)) B A C|≤_
  rw [←he,cutoffEnergy_response]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,_root_.sum_apply]
  have hw' : |wilsonReserve*iteratedFDeriv ℝ 2 (WilsonConditionalSources.selectedEnergy n V T) B ![A,C]|≤
      wilsonReserve*(WilsonConditionalSources.sourceCurvatureBudget*mass (scale w A)) := by
    rw [abs_mul,abs_of_pos wilsonReserve_pos,he]
    exact mul_le_mul_of_nonneg_left hWilson wilsonReserve_pos.le
  have hh:=(abs_add_le _ _).trans (add_le_add hw' hp)
  simpa only [referenceWeightedHessianBudget,add_mul,mul_assoc] using hh

lemma cutoffEnergy_weighted_hessian_bound (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀i,‖B i‖≤1)
    {η : ℝ} (hηc : |η|≤centerRate) (hηg : |η|≤factorDecayRate/1024) (o : RootIndex n) :
    |fderiv ℝ (fderiv ℝ (cutoffEnergy n j K V T)) B A
      (scale (fun i=>(referenceWeight η n o i)^2) A)|≤
      referenceWeightedHessianBudget*mass (scale (referenceWeight η n o) A) := by
  apply cutoffEnergy_weighted_hessian_bound_ratio n j K V T B A hB
    (referenceWeight η n o) (fun i => localWeight_pos _ _ _) (abs_nonneg η)
    (hηg.trans (by linarith [factorDecayRate_pos])) _ (referenceWeight_oscillation n hηc o)
  intro i l
  exact (localWeight_comparison _ _ _ le_rfl).2

lemma integerEnergy_weighted_hessian_bound_ratio (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ‖B‖<1)
    (w : RootIndex n → ℝ) (hw : ∀ i, 0 < w i)
    {a : ℝ} (ha : 0 ≤ a) (haw : a ≤ factorDecayRate/32)
    (hweight : ∀ i l, w i ≤ Real.exp (a*dist (origin n 0 i) (origin n 0 l))*w l)
    (hosc : ∀ i l,dist (origin n 0 i) (origin n 0 l) ≤ 4 → |w i-w l| ≤ (8*centerRate)*w l) :
    |fderiv ℝ (fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X))) B A
      (scale (fun i=>(w i)^2) A)|≤
      referenceWeightedHessianBudget*mass (scale w A) := by
  have ht:=(continuous_eval_const ![A,scale (fun i=>(w i)^2) A]).tendsto _ |>.comp
    (cutoffEnergy_responses_tendsto n j V T 2 B hB)
  have hh:=ht.abs
  simp only [Function.comp_def,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  exact le_of_tendsto hh (Filter.Eventually.of_forall (fun K=>
    cutoffEnergy_weighted_hessian_bound_ratio n j K V T B A
      (fun i=>(norm_le_pi_norm B i).trans hB.le) w hw ha haw hweight hosc))


lemma integerEnergy_weighted_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ‖B‖<1)
    {η : ℝ} (hηc : |η|≤centerRate) (hηg : |η|≤factorDecayRate/1024) (o : RootIndex n) :
    |fderiv ℝ (fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X))) B A
      (scale (fun i=>(referenceWeight η n o i)^2) A)|≤
      referenceWeightedHessianBudget*mass (scale (referenceWeight η n o) A) := by
  apply integerEnergy_weighted_hessian_bound_ratio n j V T B A hB
    (referenceWeight η n o) (fun i => localWeight_pos _ _ _) (abs_nonneg η)
    (hηg.trans (by linarith [factorDecayRate_pos])) _ (referenceWeight_oscillation n hηc o)
  intro i l
  exact (localWeight_comparison _ _ _ le_rfl).2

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

private lemma centerRate_lower : (1:ℝ)/(10:ℝ)^29≤centerRate := by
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

/-- The support-diameter comparison permits wider logarithmic weights
within the original source Hessian budget. -/
lemma frozenSpatialRate_wide_admissible :
    32*WilsonGaussianSourceLocality.frozenSpatialRate≤centerRate ∧
      32*WilsonGaussianSourceLocality.frozenSpatialRate≤factorDecayRate/32 := by
  have hg : 32*WilsonGaussianSourceLocality.frozenSpatialRate≤factorDecayRate/32 := by
    unfold WilsonGaussianSourceLocality.frozenSpatialRate
    have h := min_le_left factorDecayRate SU2WilsonAveragedConditionalLocality.conditionalInverseRate
    linarith only [h]
  refine ⟨?_,hg⟩
  have hh:=div_le_div_of_nonneg_right factorDecayRate_upper (by norm_num : (0:ℝ)≤32)
  exact (hg.trans hh).trans ((by norm_num : ((1:ℝ)/(10:ℝ)^28)/32≤1/(10:ℝ)^29).trans centerRate_lower)

lemma frozenSpatialRate_admissible :
    |WilsonGaussianSourceLocality.frozenSpatialRate|≤centerRate ∧
      |WilsonGaussianSourceLocality.frozenSpatialRate|≤factorDecayRate/1024 := by
  rw [abs_of_pos WilsonGaussianSourceLocality.frozenSpatialRate_pos]
  obtain ⟨hc,hf⟩ := frozenSpatialRate_wide_admissible
  constructor <;> linarith only [hc,hf,WilsonGaussianSourceLocality.frozenSpatialRate_pos]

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

lemma cutoffRow_eq_truncatedRow (n j : ℕ) (K : Finset Offset) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) (A : Tangent n) :
    cutoffRow n j K V p b A=WilsonReferenceTruncation.truncatedRow j K (rootedChart n V A) p b := rfl

lemma cutoffEnergy_eq_truncatedEnergyTerm (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    cutoffEnergy n j K V T A=∑p∈T,WilsonReferenceTruncation.truncatedEnergyTerm j K (rootedChart n V A) p := rfl

lemma integerChord_reference_bound (n : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k : Offset) :
    ‖WilsonKineticCompletion.chord (integerBased (rootedChart n V 0) p k)‖≤θ := by
  rw [rootedChart_zero,integerBased,WilsonKineticCompletion.conjugate_chord,(SU2WilsonAveragedKernel.frame _ _).norm_map]
  exact fine_reference_chord V hθ hV _

lemma pairTerm_force_bound (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => pairTerm n j V p k l X) 0 C|≤
      3*θ*pairMajorant j p.2.1.1 p.2.1.2 k l 1*‖C‖ := by
  let f := fun X : Tangent n => WilsonKineticCompletion.chord (integerBased (rootedChart n V X) p k)
  let g := fun X : Tangent n => WilsonKineticCompletion.chord (integerBased (rootedChart n V X) p l)
  let a : ℝ := 2*(length k:ℝ)+4
  let b : ℝ := 2*(length l:ℝ)+4
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hf := (integerChord_smooth n V p k).differentiable (by simp)
  have hg := (integerChord_smooth n V p l).differentiable (by simp)
  have hf0 : ‖f 0‖≤θ := integerChord_reference_bound n V hθ hV p k
  have hg0 : ‖g 0‖≤θ := integerChord_reference_bound n V hθ hV p l
  have hdf : ‖fderiv ℝ f 0 C‖≤(6*a)*‖C‖ := by
    have hh := integerChord_response n V 0 (by simp) p k 1
    simp only [norm_iteratedFDeriv_one,pow_one] at hh
    have hbnd : ‖fderiv ℝ f 0‖≤6*a := by
      dsimp only [f,a]
      nlinarith only [hh]
    exact ((fderiv ℝ f 0).le_opNorm C).trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  have hdg : ‖fderiv ℝ g 0 C‖≤(6*b)*‖C‖ := by
    have hh := integerChord_response n V 0 (by simp) p l 1
    simp only [norm_iteratedFDeriv_one,pow_one] at hh
    have hbnd : ‖fderiv ℝ g 0‖≤6*b := by
      dsimp only [g,b]
      nlinarith only [hh]
    exact ((fderiv ℝ g 0).le_opNorm C).trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  have hi : |fderiv ℝ (fun X : Tangent n => ⟪f X,g X⟫_ℝ) 0 C|≤6*θ*(a+b)*‖C‖ := by
    rw [fderiv_inner_apply ℝ (hf.differentiableAt) (hg.differentiableAt)]
    apply (abs_add_le _ _).trans
    have h1 := (abs_real_inner_le_norm (f 0) (fderiv ℝ g 0 C)).trans
      (mul_le_mul hf0 hdg (norm_nonneg _) hθ)
    have h2 := (abs_real_inner_le_norm (fderiv ℝ f 0 C) (g 0)).trans
      (mul_le_mul hdf hg0 (norm_nonneg _) (by positivity))
    nlinarith only [h1,h2]
  change |fderiv ℝ (fun X : Tangent n => ((1/2:ℝ)*pairCoefficient j p.2.1.1 p.2.1.2 k l)*⟪f X,g X⟫_ℝ) 0 C|≤_
  rw [fderiv_const_mul ((hf.differentiableAt).inner ℝ (hg.differentiableAt)),_root_.smul_apply,
    smul_eq_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hh := mul_le_mul
    (mul_le_mul_of_nonneg_left (pairCoefficient_abs j p.2.1.1 p.2.1.2 k l) (by norm_num : (0:ℝ)≤1/2))
    hi (abs_nonneg _) (by positivity)
  apply hh.trans
  unfold pairMajorant pairCost
  push_cast
  rw [pow_one]
  dsimp only [a,b] at *
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg (factorCoefficient j p.2.1.1 p.2.1.2 k)))
    (norm_nonneg (factorCoefficient j p.2.1.1 p.2.1.2 l)))
    (mul_nonneg (add_nonneg ha hb) (norm_nonneg C))]

lemma pairTerm_force_local (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => pairTerm n j V p k l X) 0 C|≤
      3*θ*pairMajorant j p.2.1.1 p.2.1.2 k l 1*(∑ i∈WilsonConditionalWinding.pairRootSupport n p k l,‖C i‖) := by
  let P := WilsonConditionalThird.projectSupport n (WilsonConditionalWinding.pairRootSupport n p k l)
  let F := fun X : Tangent n => pairTerm n j V p k l X
  have he : F=F ∘ P := by
    funext X
    apply pairTerm_depends n j V p k l
    intro i hi
    change X i=WilsonConditionalThird.projectSupport n (WilsonConditionalWinding.pairRootSupport n p k l) X i
    simp only [WilsonConditionalThird.projectSupport_apply,hi,ite_true]
  have hd : fderiv ℝ F 0 C=fderiv ℝ F 0 (P C) := by
    have hh := P.iteratedFDeriv_comp_right (pairTerm_smooth n j V p k l) 0 (i := 1) (by simp)
    rw [←he] at hh
    have h := congrArg (fun L : (Tangent n) [×1]→L[ℝ] ℝ => L ![C]) hh
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_one_apply,
      Matrix.cons_val_zero,P.map_zero] using h
  change |fderiv ℝ F 0 C|≤_
  rw [hd]
  exact (pairTerm_force_bound n j V hθ hV p k l (P C)).trans
    (mul_le_mul_of_nonneg_left (WilsonConditionalThird.projectSupport_norm n (WilsonConditionalWinding.pairRootSupport n p k l) C)
      (by positivity [pairMajorant_nonneg j p.2.1.1 p.2.1.2 k l 1]))



lemma cutoffEnergy_force_bound (n j : ℕ) (K : Finset Offset) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (C : Tangent n) :
    |fderiv ℝ (cutoffEnergy n j K V T) 0 C|≤referenceForceBudget*θ*(∑i,‖C i‖) := by
  have hd:=congrArg (fun L : (Tangent n) [×1]→L[ℝ] ℝ=>L ![C])
    (cutoffEnergy_response n j K V T 1 0)
  simp only [_root_.add_apply,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    iteratedFDeriv_one_apply,Matrix.cons_val_zero] at hd
  rw [hd]
  have hw:=WilsonConditionalSources.selectedEnergy_force_bound n V hθ hV T C
  have hp : |∑p∈T,∑k∈K,∑l∈K,fderiv ℝ (pairTerm n j V p k l) 0 C|≤
      (18*WilsonKineticResponse.pairResponseBudget 2)*θ*(∑i,‖C i‖) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun l _=>pairTerm_force_local n j V hθ hV p k l C)))))).trans
    have hm:=selected_pair_mass n j K K T 1 (by norm_num) (η:=0)
      (by positivity [factorDecayRate_pos]) (fun i=>‖C i‖) (fun _=>norm_nonneg _)
    simp only [mul_zero,zero_mul,Real.exp_zero,one_mul] at hm
    have hh:=mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ)≤3) hθ)
    convert! hh using 1
    · simp only [mul_sum,mul_assoc]
    · ring
  have hw' : |wilsonReserve*fderiv ℝ (WilsonConditionalSources.selectedEnergy n V T) 0 C|≤
      wilsonReserve*(18*θ*(∑i,‖C i‖)) := by
    rw [abs_mul,abs_of_pos wilsonReserve_pos]
    exact mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le
  exact ((abs_add_le _ _).trans (add_le_add hw' hp)).trans_eq (by unfold referenceForceBudget;ring)

lemma integerEnergy_force_bound (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) 0 C|≤
      referenceForceBudget*θ*(∑i,‖C i‖) := by
  have ht:=(continuous_eval_const ![C]).tendsto _ |>.comp
    (cutoffEnergy_responses_tendsto n j V T 1 0 (by simp))
  have hh:=ht.abs
  simp only [Function.comp_def,iteratedFDeriv_one_apply,Matrix.cons_val_zero] at hh
  exact le_of_tendsto hh (Filter.Eventually.of_forall (fun K=>cutoffEnergy_force_bound n j K V hθ hV T C))

lemma sourceHamiltonian_fderiv (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B C : Tangent n) (hB : ‖B‖<1) :
    fderiv ℝ (sourceHamiltonian n j β α V T t) B C=
      fderiv ℝ (hamiltonian n β α V) B C-
        t*β*fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) B C := by
  have hH : ContDiffAt ℝ 2 (hamiltonian n β α V) B:=
    (WilsonConditionalThird.contDiffAt_hamiltonian_three n β α V B
      (fun i=>((norm_le_pi_norm B i).trans_lt hB).trans_le (by linarith only [Real.two_le_pi]))).of_le (by norm_num)
  have hBe : B∈Metric.ball (0 : Tangent n) 1:=by simpa only [Metric.mem_ball,dist_zero_right] using hB
  have hF : ContDiffAt ℝ 2 (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) B:=
    (((integerEnergy_smooth n j V T).of_le (by norm_num : (2:ℕ∞ω)≤∞)) B hBe).contDiffAt
      (Metric.isOpen_ball.mem_nhds hBe)
  have hh:=(hH.differentiableAt (by norm_num)).hasFDerivAt.sub
    ((hF.differentiableAt (by norm_num)).hasFDerivAt.const_mul (t*β))
  exact congrArg (fun L : Tangent n→L[ℝ]ℝ=>L C) hh.fderiv

private lemma centerGap_le_one : centerGap≤1 := by
  have he : centerGap=1/(Real.pi^2*65544) := by norm_num [centerGap,kineticRate];ring
  rw [he]
  apply (div_le_one (by positivity : 0<Real.pi^2*65544)).mpr
  nlinarith only [Real.two_le_pi,sq_nonneg (Real.pi-2)]

lemma sourceHamiltonian_force_bound (n j : ℕ) {β α t θ : ℝ}
    (hβ : 0≤β) (hα : 0≤α) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (hθ : 0≤θ) (V : Field n)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (C : Tangent n) :
    |fderiv ℝ (sourceHamiltonian n j β α V T t) 0 C|≤36*β*θ*(∑i,‖C i‖) := by
  rw [sourceHamiltonian_fderiv n j β α V T t 0 C (by simp)]
  have htB : t*referenceForceBudget≤1 := by
    have hh:=(mul_le_mul_of_nonneg_right ht referenceHessianBudget_pos.le).trans frozen_rate_hessian_budget
    have he:=mul_le_mul_of_nonneg_left referenceForceBudget_le ht0
    nlinarith only [hh,he,centerGap_le_one]
  have hE:=mul_le_mul_of_nonneg_left (integerEnergy_force_bound n j V hθ hV T C) (mul_nonneg ht0 hβ)
  have hH:=logHamiltonian_force_bound n hβ hα hθ V hV C
  have hs : 0≤∑i,‖C i‖:=sum_nonneg (fun _ _=>norm_nonneg _)
  have hterm : |t*β*fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) 0 C|≤
      t*β*(referenceForceBudget*θ*(∑i,‖C i‖)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg hβ]
    exact hE
  have hl:=mul_le_mul_of_nonneg_right htB (mul_nonneg hβ (mul_nonneg hθ hs))
  exact ((abs_sub _ _).trans (add_le_add hH hterm)).trans (by
    have hh : 0≤β*(θ*(∑i,‖C i‖)):=mul_nonneg hβ (mul_nonneg hθ hs)
    nlinarith only [hl,hh])

def weight (n : ℕ) (o i : RootIndex n) : ℝ := referenceWeight WilsonGaussianSourceLocality.frozenSpatialRate n o i

def weightMass : ℝ := 49*exponentialVolumeBound 4 (2*WilsonGaussianSourceLocality.frozenSpatialRate)
lemma weightMass_pos : 0<weightMass := by
  unfold weightMass exponentialVolumeBound
  have he : Real.exp (-(2*WilsonGaussianSourceLocality.frozenSpatialRate/(4:ℝ)))<1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [WilsonGaussianSourceLocality.frozenSpatialRate_pos])
  have hd : 0<1-Real.exp (-(2*WilsonGaussianSourceLocality.frozenSpatialRate/(4:ℝ))) := sub_pos.mpr he
  push_cast
  exact mul_pos (by norm_num)
    (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) (inv_pos.mpr hd)) _))
lemma weight_pos (n : ℕ) (o i : RootIndex n) : 0<weight n o i := Real.exp_pos _
lemma weight_le_one (n : ℕ) (o i : RootIndex n) : weight n o i≤1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr WilsonGaussianSourceLocality.frozenSpatialRate_pos.le) dist_nonneg)
lemma weight_self (n : ℕ) (o : RootIndex n) : weight n o o=1 := by
  simp only [weight,referenceWeight,localWeight,dist_self,mul_zero,Real.exp_zero]
lemma weight_mass_le (n : ℕ) (o : RootIndex n) : (∑ i,(weight n o i)^2)≤weightMass := by
  have he (i : RootIndex n) : (weight n o i)^2=
      Real.exp (-(2*WilsonGaussianSourceLocality.frozenSpatialRate)*dist (SU2WilsonAveragedResolvent.origin n 0 o) (SU2WilsonAveragedResolvent.origin n 0 i)) := by
    rw [weight,referenceWeight,localWeight,sq,←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact root_weight_sum n o (mul_pos (by norm_num) WilsonGaussianSourceLocality.frozenSpatialRate_pos)

lemma contDiffAt_sourceHamiltonian_radius (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (sourceHamiltonian n j β α V T t) B := by
  apply contDiffAt_sourceHamiltonian
  have hn : ‖B‖≤r:=(pi_norm_le_iff_of_nonneg hr).mpr hB
  exact hn.trans_lt (hrsmall.trans_lt (by norm_num : (1:ℝ)/66<1))

lemma weighted_hessian (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖≤calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (o : RootIndex n) :
    (β*centerGap/4)*mass (scale (weight n o) A)≤
      fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) B A
        (scale (fun i => (weight n o i)^2) A) :=
  fixed_source_weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V B A hB hV T o

def sourceCenterConstant : ℝ := (144/centerGap)*Real.sqrt weightMass
lemma sourceCenterConstant_pos : 0<sourceCenterConstant :=
  mul_pos (div_pos (by norm_num) centerGap_pos) (Real.sqrt_pos.mpr weightMass_pos)

def sourceCenterThreshold (p : ℝ) : ℝ :=
  max 1 (max (thermalThreshold 4 p) ((2*sourceCenterConstant*p/calibratedRadius)^2))

lemma sourceCenterThreshold_margin {p β : ℝ} (hp : 0 ≤ p) (hβ : sourceCenterThreshold p ≤ β) :
    sourceCenterConstant * (p / Real.sqrt β) ≤ calibratedRadius / 2 := by
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hCpos := sourceCenterConstant_pos
  have hrpos := calibratedRadius_pos
  have hs : (2 * sourceCenterConstant * p / calibratedRadius) ^ 2 ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hroot : 2 * sourceCenterConstant * p / calibratedRadius ≤ Real.sqrt β :=
    (Real.le_sqrt (by positivity) hβ0.le).mpr hs
  have hh := (div_le_iff₀ calibratedRadius_pos).mp hroot
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ = (2 * sourceCenterConstant * p) / Real.sqrt β := by ring
    _ ≤ calibratedRadius :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr (by nlinarith only [hh])


theorem source_chart_minimum_bound (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : B ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (sourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) B)
    (o : RootIndex n) : ‖B o‖ ≤ sourceCenterConstant*(p/Real.sqrt β) := by
  let H := sourceHamiltonian n j β α V T t
  have hβ0 : 0 < β := by linarith only [hβ]
  have hθ : 0 ≤ p/Real.sqrt β := div_nonneg hp (Real.sqrt_nonneg _)
  have hBB (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius :=
    (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  have htB (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(u • B) i‖ ≤ calibratedRadius := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hBB i)
  have hw (i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hw1 (i : RootIndex n) : weight n o i ≤ 1 :=
    weight_le_one n o i
  have hgrad := weighted_gradient_lower H (weight n o) B
    (fun u hu => contDiffAt_sourceHamiltonian_radius n j β α V T t (u • B) calibratedRadius_pos.le
      (min_le_left _ _) (htB u hu))
    (fun u hu => weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V (u • B) B (htB u hu) hV T o)
  have hforce : |fderiv ℝ H 0 (scale (fun i => (weight n o i)^2) B)| ≤
      (36*β*(p/Real.sqrt β))*∑ i,(weight n o i)^2*‖B i‖ := by
    have hh := sourceHamiltonian_force_bound n j hβ0.le (by linarith only [hα4]) ht0 ht hθ V hV T
      (scale (fun i => (weight n o i)^2) B)
    simpa only [Mettapedia.ProbabilityTheory.LocalConvexity.scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (weight n o _))] using hh
  have hstat := weighted_stationary_of_isMinOn_closedBall H (weight n o) B
    calibratedRadius_pos.le hw hw1 hB hmin
    ((contDiffAt_sourceHamiltonian_radius n j β α V T t B calibratedRadius_pos.le
      (min_le_left _ _) hBB).differentiableAt (by norm_num))
  have hm := mass_le_of_weighted_stationary H (weight n o) B
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num : (0:ℝ)<4)) hw hgrad hforce hstat
  have hsingle : ‖B o‖^2 ≤ mass (scale (weight n o) B) := by
    have hh := single_le_sum (fun i (_ : i ∈ (univ : Finset (RootIndex n))) =>
      sq_nonneg ‖scale (weight n o) B i‖) (mem_univ o)
    simpa only [mass,scale,weight_self,one_smul] using hh
  have hlo := mul_le_mul_of_nonneg_left hsingle (sq_nonneg (β*centerGap/4))
  have hhi := mul_le_mul_of_nonneg_left (weight_mass_le n o)
    (sq_nonneg (36*β*(p/Real.sqrt β)))
  have hb : (β*centerGap/4)^2*‖B o‖^2 ≤ (36*β*(p/Real.sqrt β))^2*weightMass :=
    hlo.trans (hm.trans hhi)
  have hcancel : centerGap^2*‖B o‖^2 ≤ (144*(p/Real.sqrt β))^2*weightMass := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ0)).mp
    nlinarith only [hb]
  have hC : (centerGap*(sourceCenterConstant*(p/Real.sqrt β)))^2 =
      (144*(p/Real.sqrt β))^2*weightMass := by
    unfold sourceCenterConstant
    field_simp [centerGap_pos.ne']
    rw [Real.sq_sqrt weightMass_pos.le]
    ring
  have hh : (centerGap*‖B o‖)^2 ≤ (centerGap*(sourceCenterConstant*(p/Real.sqrt β)))^2 := by
    rw [hC,mul_pow]
    exact hcancel
  have hh' := (sq_le_sq₀ (mul_nonneg centerGap_pos.le (norm_nonneg _))
    (mul_nonneg centerGap_pos.le (mul_nonneg sourceCenterConstant_pos.le hθ))).mp hh
  exact (mul_le_mul_iff_right₀ centerGap_pos).mp hh'

/-- A genuine minimizing stationary field for every source in the fixed
interval. No equality of the sourced and unsourced minima is asserted. -/
theorem exists_source_center (p : ℝ) (hp : 0 ≤ p) {β α t : ℝ}
    (hβ : sourceCenterThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate) (n j : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ sourceCenterConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (sourceHamiltonian n j β α V T t) b=0 ∧
      IsMinOn (sourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) b := by
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hc : ContinuousOn (sourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) := by
    intro B hB
    apply (contDiffAt_sourceHamiltonian_radius n j β α V T t B calibratedRadius_pos.le (min_le_left _ _) ?_).continuousAt.continuousWithinAt
    intro i
    exact (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  obtain ⟨B,hB,hmin⟩ := (isCompact_closedBall (0 : Tangent n) calibratedRadius).exists_isMinOn
    ⟨0,by simpa only [Metric.mem_closedBall,dist_self] using calibratedRadius_pos.le⟩ hc
  have hb (i : RootIndex n) := source_chart_minimum_bound n j hα4 hα8 hp hβ1 hlarge ht0 ht V hV T B hB hmin i
  have hb2 (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius/2 :=
    (hb i).trans (sourceCenterThreshold_margin hp hβ)
  have hn : ‖B‖ < calibratedRadius :=
    ((pi_norm_le_iff_of_nonneg (div_nonneg calibratedRadius_pos.le (by norm_num : (0:ℝ) ≤ 2))).mpr hb2).trans_lt
      (by linarith only [calibratedRadius_pos])
  have hnhds : Metric.closedBall (0 : Tangent n) calibratedRadius ∈ 𝓝 B :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hn))
      Metric.ball_subset_closedBall
  exact ⟨B,hb,hb2,(hmin.isLocalMin hnhds).fderiv_eq_zero,hmin⟩

lemma source_centered_radial_nonneg (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b A : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hA : ‖A‖ ≤ calibratedRadius)
    (hstation : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0) (o : RootIndex n) :
    0 ≤ fderiv ℝ (sourceHamiltonian n j β α V T t) A
      (scale (fun i => (weight n o i)^2) (A-b)) := by
  have hseg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+u • (A-b)) i‖ ≤ calibratedRadius :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le
      ((norm_le_pi_norm b i).trans hb) ((norm_le_pi_norm A i).trans hA) hu
  have hh := weighted_gradient_lower_from (sourceHamiltonian n j β α V T t) (weight n o) b (A-b)
    (fun u hu => contDiffAt_sourceHamiltonian_radius n j β α V T t _ calibratedRadius_pos.le
      (min_le_left _ _) (hseg u hu))
    (fun u hu => weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V _ (A-b) (hseg u hu) hV T o)
  rw [add_sub_cancel,hstation] at hh
  simp only [_root_.zero_apply,sub_zero] at hh
  exact (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hβ]) centerGap_pos.le) (by norm_num))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hh

/-- Selected second moments under the actual sourced normalization. The
same constants work for every selected complete source and every test set. -/

def fluctuationEntropy : ℝ := 72*weightMass/centerGap
lemma fluctuationEntropy_pos : 0<fluctuationEntropy :=
  div_pos (mul_pos (by norm_num) weightMass_pos) centerGap_pos

def boundaryScoreBudget : ℝ := 6*weightMass/calibratedRadius
lemma boundaryScoreBudget_pos : 0<boundaryScoreBudget :=
  div_pos (mul_pos (by norm_num) weightMass_pos) calibratedRadius_pos

theorem source_second_moment_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hstation : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0)
    (S : Finset (RootIndex n)) :
    (∫ X in Metric.closedBall 0 calibratedRadius,
      (∑ i ∈ S,‖X i-b i‖^2)*Real.exp (-sourceHamiltonian n j β α V T t X)) /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n j β α V T t X)) ≤
        (fluctuationEntropy)*(S.card : ℝ)/β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 2 (sourceHamiltonian n j β α V T t) A :=
    contDiffAt_sourceHamiltonian_radius n j β α V T t A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    weight_le_one n o i
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.block_second_moment_le
    calibratedRadius_pos WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius
    (sourceHamiltonian n j β α V T t) hH b hb hstation (weight n) hs hs1
    (weight_self n)
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) (weight_mass_le n)
    (fun o A hA v => weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V A v (fun i => (norm_le_pi_norm A i).trans hA) hV T o) S
  norm_num only [Fintype.card_fin] at hh
  convert! hh using 1
  unfold fluctuationEntropy
  field_simp [hβ0.ne',centerGap_pos.ne']
  ring

/-- The source does not change the finite-boundary score budget. -/
theorem source_normalized_score_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstation : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0)
    (C : Tangent n) :
    |∫ X in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (sourceHamiltonian n j β α V T t) X C*Real.exp (-sourceHamiltonian n j β α V T t X)| /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n j β α V T t X)) ≤
        boundaryScoreBudget*(∑ i : RootIndex n,‖C i‖) := by
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (sourceHamiltonian n j β α V T t) A :=
    (contDiffAt_sourceHamiltonian_radius n j β α V T t A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)).of_le (by norm_num)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    weight_le_one n o i
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.block_normalized_score_le
    calibratedRadius_pos WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius
    (sourceHamiltonian n j β α V T t) hH b hb (weight n) hs hs1
    (weight_self n) (weight_mass_le n)
    (fun o A hA => source_centered_radial_nonneg n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b A
      (hb.trans (by linarith only [calibratedRadius_pos])) hA hstation o)
    (source_chart_partition_pos n j β α V T t) C
  norm_num only [Fintype.card_fin] at hh
  simpa only [boundaryScoreBudget] using hh



lemma source_chart_displacement_integrable (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (b : Tangent n) :
    Integrable (fun X : Tangent n=>X-b)
      ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
        (fun X=>-sourceHamiltonian n j β α V T t X)) := by
  let μ:=(volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
    (fun X=>-sourceHamiltonian n j β α V T t X)
  have : IsProbabilityMeasure μ:=source_chart_probability n j β α V T t
  have hc : Continuous (fun X : Tangent n=>X-b):=continuous_id.sub continuous_const
  apply (integrable_const (calibratedRadius+‖b‖) : Integrable (fun _ : Tangent n=>calibratedRadius+‖b‖) μ).mono' hc.aestronglyMeasurable
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
  have hx : ‖X‖≤calibratedRadius:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hX
  exact (norm_sub_le X b).trans (add_le_add hx le_rfl)


end Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingSource
