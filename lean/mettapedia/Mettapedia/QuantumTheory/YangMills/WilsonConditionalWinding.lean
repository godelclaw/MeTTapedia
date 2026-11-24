/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReference
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingSources
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingLocality


/-!
# Complete winding sources in rooted Wilson coordinates

Positive finite path cutoffs retain the actual ordered integer connectors.
Their local response budgets are uniform before cutoff, volume, reference
depth and retained field. Coefficient decay pays all polynomial path costs,
including support incidence and derivative order.

The complete source is the limit of these positive cutoffs. Every derivative
series converges on the unit rooted chart, and its Hessian obeys the same
counting-mass budget as the short reference. This is a response theorem;
it does not replace a normalized source comparison or the large-field law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalWinding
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

abbrev Offset:=Fin 4→ℤ

def cutoffRow (n j : ℕ) (K : Finset Offset) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) (A : Tangent n) : ℍ:=
  ∑k∈K,realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k)

def cutoffEnergy (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) : ℝ:=
  ∑p∈T,(wilsonReserve*finePlaquetteMark n 0 V p A+
    (1/2:ℝ)*(‖cutoffRow n j K V p false A‖^2+‖cutoffRow n j K V p true A‖^2))

lemma cutoffEnergy_nonneg (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) : 0≤cutoffEnergy n j K V T A := by
  unfold cutoffEnergy
  apply sum_nonneg
  intro p _
  have hp : 0≤finePlaquetteMark n 0 V p A:=(potential_bounds _).1
  positivity [wilsonReserve_pos]

lemma root_link_jet (n : ℕ) (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (e : Link 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n=>quaternion (rootedChart n V A e)) B 3 :=
  ⟨contDiff_quaternion_rootedChart n V e,WilsonConditionalThird.rooted_link_jet_bound n V B hB e⟩

lemma root_walk_jet (n : ℕ) (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (x : Site 4 (doubleIndex n)) (ds : List (Fin 4)) :
    JetBoundAt (fun A : Tangent n=>quaternion (walk (rootedChart n V A) x ds)) B (3*(ds.length:ℝ)) := by
  induction ds generalizing x with
  | nil=>simpa only [walk,quaternion_one,List.length_nil,Nat.cast_zero,mul_zero] using (jet_one (x:=B))
  | cons μ ds ih=>
    have hh:=jet_mul (by norm_num : (0:ℝ)≤3) (by positivity : (0:ℝ)≤3*(ds.length:ℝ))
      (root_link_jet n V B hB (x,μ)) (ih (x+step μ))
    simpa only [walk,quaternion_mul,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] using hh

lemma root_axis_jet (n : ℕ) (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (x : Site 4 (doubleIndex n)) (μ : Fin 4) (z : ℤ) :
    JetBoundAt (fun A : Tangent n=>quaternion (axisTransport (rootedChart n V A) x μ z)) B (3*(z.natAbs:ℝ)) := by
  unfold axisTransport
  split_ifs
  · simpa only [SU2WilsonAveragedLinearization.quaternion_inv_star,List.length_replicate] using
      jet_star (root_walk_jet n V B hB (x+z • step μ) (List.replicate z.natAbs μ))
  · simpa only [List.length_replicate] using root_walk_jet n V B hB x (List.replicate z.natAbs μ)

lemma root_integerConnector_jet (n : ℕ) (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (x : Site 4 (doubleIndex n)) (k : Offset) :
    JetBoundAt (fun A : Tangent n=>quaternion (integerConnector (rootedChart n V A) x k)) B (3*(length k:ℝ)) := by
  have h0:=root_axis_jet n V B hB (integerPoint x k 0) 0 (k 0)
  have h1:=root_axis_jet n V B hB (integerPoint x k 1) 1 (k 1)
  have h2:=root_axis_jet n V B hB (integerPoint x k 2) 2 (k 2)
  have h3:=root_axis_jet n V B hB (integerPoint x k 3) 3 (k 3)
  have hh:=jet_mul (by positivity) (by positivity)
    (jet_mul (by positivity) (by positivity) (jet_mul (by positivity) (by positivity) h0 h1) h2) h3
  convert hh using 1
  · simp only [integerConnector,quaternion_mul]
  · simp only [Mettapedia.Analysis.ExponentialLattice.length,Fin.sum_univ_four,Nat.cast_add]
    ring

lemma root_integerBased_jet (n : ℕ) (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (p : Plaquette 4 (doubleIndex n)) (k : Offset) :
    JetBoundAt (fun A : Tangent n=>quaternion (integerBased (rootedChart n V A) p k)) B
      (3*(2*(length k:ℝ)+4)) := by
  have hc:=root_integerConnector_jet n V B hB p.1 k
  have h0:=root_link_jet n V B hB (linkAt (p.1+residue (doubleIndex n) k,p.2) 0)
  have h1:=root_link_jet n V B hB (linkAt (p.1+residue (doubleIndex n) k,p.2) 1)
  have h2:=root_link_jet n V B hB (linkAt (p.1+residue (doubleIndex n) k,p.2) 2)
  have h3:=root_link_jet n V B hB (linkAt (p.1+residue (doubleIndex n) k,p.2) 3)
  have hp:=jet_mul (by positivity) (by positivity)
    (jet_mul (by positivity) (by positivity)
      (jet_mul (by positivity) (by positivity) h0 h1) (jet_star h2)) (jet_star h3)
  have hh:=jet_mul (by positivity) (by positivity)
    (jet_mul (by positivity) (by positivity) hc hp) (jet_star hc)
  convert hh using 1
  · simp only [integerBased,holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  · ring

lemma integerChord_smooth (n : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) (k : Offset) :
    ContDiff ℝ ω (fun A : Tangent n=>WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k)) :=
  (root_integerBased_jet n V 0 (by simp) p k).1.sub contDiff_const

lemma integerChord_response (n : ℕ) (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (p : Plaquette 4 (doubleIndex n)) (k : Offset) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A : Tangent n=>WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k)) B‖≤
      2*3^r*(2*(length k:ℝ)+4)^r := by
  have hh:=root_integerBased_jet n V B hB p k
  by_cases hr : r=0
  · subst r
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact norm_chord_le_two _
  · rw [show (fun A : Tangent n=>WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k))=
      (fun A : Tangent n=>quaternion (integerBased (rootedChart n V A) p k))-(fun _=>(1:ℍ)) from rfl,
      iteratedFDeriv_sub_apply (hh.1.of_le (by simp)).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hr,Pi.zero_apply,sub_zero]
    have hN : 0≤3^r*(2*(length k:ℝ)+4)^r:=by positivity
    have h:=hh.2 r
    rw [mul_pow] at h
    nlinarith only [h,hN]

lemma cutoffRow_smooth (n j : ℕ) (K : Finset Offset) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) : ContDiff ℝ ω (cutoffRow n j K V p b):=
  ContDiff.sum (fun k _=>(integerChord_smooth n V p k).const_smul _)

lemma cutoffRow_tendsto (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) (A : Tangent n) :
    Tendsto (fun K : Finset Offset=>cutoffRow n j K V p b A) atTop
      (𝓝 (integerRow j (rootedChart n V A) p b)) := by
  exact (summable_integerRow j (rootedChart n V A) p b).hasSum

lemma cutoffEnergy_tendsto (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    Tendsto (fun K : Finset Offset=>cutoffEnergy n j K V T A) atTop
      (𝓝 (integerEnergy j T (rootedChart n V A))) := by
  unfold cutoffEnergy integerEnergy
  apply tendsto_finsetSum
  intro p _
  have hh:=(((cutoffRow_tendsto n j V p false A).norm.pow 2).add
    ((cutoffRow_tendsto n j V p true A).norm.pow 2)).const_mul (1/2:ℝ)
  exact tendsto_const_nhds.add hh



def pairCoefficient (j : ℕ) (μ ν : Fin 4) (k h : Offset) : ℝ:=
  realCoefficient j μ ν false k*realCoefficient j μ ν false h+
    realCoefficient j μ ν true k*realCoefficient j μ ν true h

lemma pairCoefficient_abs (j : ℕ) (μ ν : Fin 4) (k h : Offset) :
    |pairCoefficient j μ ν k h|≤2*‖factorCoefficient j μ ν k‖*‖factorCoefficient j μ ν h‖ := by
  unfold pairCoefficient
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hf:=mul_le_mul (abs_realCoefficient_le j μ ν false k) (abs_realCoefficient_le j μ ν false h)
    (abs_nonneg _) (norm_nonneg _)
  have ht:=mul_le_mul (abs_realCoefficient_le j μ ν true k) (abs_realCoefficient_le j μ ν true h)
    (abs_nonneg _) (norm_nonneg _)
  linarith only [hf,ht]

def pairTerm (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) (k h : Offset)
    (A : Tangent n) : ℝ:=
  ((1/2:ℝ)*pairCoefficient j p.2.1.1 p.2.1.2 k h)*
    ⟪WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k),
      WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p h)⟫_ℝ

def pairCost (k h : Offset) : ℕ:=2*(length k+length h)+8

def pairMajorant (j : ℕ) (μ ν : Fin 4) (k h : Offset) (r : ℕ) : ℝ:=
  4*‖factorCoefficient j μ ν k‖*‖factorCoefficient j μ ν h‖*(pairCost k h:ℝ)^r
lemma pairMajorant_nonneg (j : ℕ) (μ ν : Fin 4) (k h : Offset) (r : ℕ) : 0≤pairMajorant j μ ν k h r := by
  unfold pairMajorant;positivity

lemma pairTerm_smooth (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    ContDiff ℝ ω (pairTerm n j V p k h) :=
  contDiff_const.mul ((integerChord_smooth n V p k).inner ℝ (integerChord_smooth n V p h))

lemma pairTerm_response (n j : ℕ) (V : Field n) (B : Tangent n) (hB : ∀i,‖B i‖≤1)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (pairTerm n j V p k h) B‖≤3^r*pairMajorant j p.2.1.1 p.2.1.2 k h r := by
  let f:=fun A : Tangent n=>WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k)
  let g:=fun A : Tangent n=>WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p h)
  have hf : ContDiff ℝ ω f:=integerChord_smooth n V p k
  have hg : ContDiff ℝ ω g:=integerChord_smooth n V p h
  have hh:=norm_inner_jet_le hf hg (a:=3*(2*(length k:ℝ)+4)) (b:=3*(2*(length h:ℝ)+4))
    (C:=2) (D:=2) (by positivity) (by positivity) (by norm_num) (by norm_num) B
    (fun r=>by simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using integerChord_response n V B hB p k r)
    (fun r=>by simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using integerChord_response n V B hB p h r) r
  change ‖iteratedFDeriv ℝ r (fun A=>((1/2:ℝ)*pairCoefficient j p.2.1.1 p.2.1.2 k h) • ⟪f A,g A⟫_ℝ) B‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((hf.inner ℝ hg).of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hbound:=mul_le_mul (mul_le_mul_of_nonneg_left (pairCoefficient_abs j p.2.1.1 p.2.1.2 k h) (by norm_num : (0:ℝ)≤1/2))
    hh (norm_nonneg _) (by positivity)
  apply hbound.trans_eq
  unfold pairMajorant pairCost
  push_cast
  rw [show 3*(2*(length k:ℝ)+4)+3*(2*(length h:ℝ)+4)=3*(2*((length k:ℝ)+(length h:ℝ))+8) by ring,mul_pow]
  ring

lemma row_square_eq (n j : ℕ) (K : Finset Offset) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) (A : Tangent n) :
    ‖cutoffRow n j K V p b A‖^2=
      ∑k∈K,∑h∈K,(realCoefficient j p.2.1.1 p.2.1.2 b k*realCoefficient j p.2.1.1 p.2.1.2 b h)*
        ⟪WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k),
          WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p h)⟫_ℝ := by
  rw [←real_inner_self_eq_norm_sq]
  unfold cutoffRow
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro h _
  rw [real_inner_comm]

lemma cutoffEnergy_pairs (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    cutoffEnergy n j K V T=fun A=>wilsonReserve*WilsonConditionalSources.selectedEnergy n V T A+
      ∑p∈T,∑k∈K,∑h∈K,pairTerm n j V p k h A := by
  funext A
  unfold cutoffEnergy WilsonConditionalSources.selectedEnergy
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [row_square_eq,row_square_eq]
  unfold pairTerm pairCoefficient
  simp only [add_mul,mul_add,sum_add_distrib]
  ring_nf
  simp only [←sum_mul]



lemma cutoffEnergy_smooth (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) : ContDiff ℝ ω (cutoffEnergy n j K V T) := by
  rw [cutoffEnergy_pairs]
  apply (contDiff_const.mul (WilsonConditionalSources.contDiff_selectedEnergy n V T)).add
  exact ContDiff.sum (fun p _=>ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pairTerm_smooth n j V p k h)))

lemma coefficient_weighted_sum (j : ℕ) (μ ν : Fin 4) (K : Finset Offset) :
    (∑k∈K,Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j μ ν k‖)≤coefficientBudget :=
  ((summable_factorCoefficient_weighted j μ ν).sum_le_tsum K (fun _ _=>by positivity)).trans
    (tsum_factorCoefficient_weighted_le j μ ν)

lemma pairCost_power (k h : Offset) (r : ℕ) :
    (pairCost k h:ℝ)^r≤(2:ℝ)^r*responseOrder r*Real.exp ((factorDecayRate/64)*(pairCost k h:ℝ)) := by
  have hη:=factorDecayRate_pos
  have hp:=(div_le_iff₀ (Nat.cast_pos.mpr r.factorial_pos : (0:ℝ)<r.factorial)).mp
    (Real.pow_div_factorial_le_exp ((factorDecayRate/64)*(pairCost k h:ℝ)) (by positivity) r)
  rw [mul_pow] at hp
  unfold responseOrder
  rw [mul_assoc,div_mul_eq_mul_div,←mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (show 0<factorDecayRate/32 by positivity) r)).mpr
  have he : 2^r*(factorDecayRate/64)^r=(factorDecayRate/32)^r := by rw [←mul_pow];congr 1;ring
  have hh:=mul_le_mul_of_nonneg_left hp (show 0≤(2:ℝ)^r by positivity)
  rw [←mul_assoc,he] at hh
  nlinarith only [hh]

private lemma pairMajorant_weighted_of_absorption (j : ℕ) (μ ν : Fin 4) (K H : Finset Offset) (r : ℕ)
    {η c : ℝ} (hη : ∀ k h : Offset,
      4*η*(pairCost k h:ℝ)+(factorDecayRate/64)*(pairCost k h:ℝ) ≤
        c+(factorDecayRate/8)*(length k:ℝ)+(factorDecayRate/8)*(length h:ℝ)) :
    (∑k∈K,∑h∈H,Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j μ ν k h r)≤
      (4*(2:ℝ)^r*Real.exp (c)*responseOrder r)*coefficientBudget^2 := by
  have hsingle (k h : Offset) : Real.exp (4*η*(pairCost k h:ℝ))*(pairCost k h:ℝ)^r≤
      (2:ℝ)^r*responseOrder r*Real.exp (c)*
        (Real.exp ((factorDecayRate/8)*(length k:ℝ))*Real.exp ((factorDecayRate/8)*(length h:ℝ))) := by
    have hh:=mul_le_mul_of_nonneg_left (pairCost_power k h r) (Real.exp_pos (4*η*(pairCost k h:ℝ))).le
    apply hh.trans
    have hex := hη k h
    have hx:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
      (show 0≤(2:ℝ)^r*responseOrder r by positivity [WilsonKineticResponse.responseOrder_pos r])
    simpa only [Real.exp_add,mul_assoc,mul_comm,mul_left_comm] using hx
  have hterm (k h : Offset) : Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j μ ν k h r≤
      (4*(2:ℝ)^r*Real.exp (c)*responseOrder r)*
      (Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j μ ν k‖)*
      (Real.exp ((factorDecayRate/8)*(length h:ℝ))*‖factorCoefficient j μ ν h‖) := by
    have hh:=mul_le_mul_of_nonneg_left (hsingle k h)
      (show 0≤4*‖factorCoefficient j μ ν k‖*‖factorCoefficient j μ ν h‖ by positivity)
    convert! hh using 1 <;> simp only [pairMajorant,mul_assoc,mul_comm,mul_left_comm]
  apply (sum_le_sum (fun k _=>sum_le_sum (fun h _=>hterm k h))).trans
  simp_rw [←mul_sum]
  rw [←sum_mul,←mul_sum]
  have hk:=coefficient_weighted_sum j μ ν K
  have hh:=coefficient_weighted_sum j μ ν H
  have hnon : 0≤∑k∈K,Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j μ ν k‖:=sum_nonneg (fun _ _=>by positivity)
  have hHnon : 0≤∑h∈H,Real.exp ((factorDecayRate/8)*(length h:ℝ))*‖factorCoefficient j μ ν h‖:=sum_nonneg (fun _ _=>by positivity)
  have ht:=mul_le_mul hk hh hHnon coefficientBudget_pos.le
  have hlast:=mul_le_mul_of_nonneg_left ht
    (show 0≤4*(2:ℝ)^r*Real.exp (c)*responseOrder r by positivity [WilsonKineticResponse.responseOrder_pos r])
  convert! hlast using 1 <;> ring


lemma pairMajorant_weighted (j : ℕ) (μ ν : Fin 4) (K H : Finset Offset) (r : ℕ)
    {η : ℝ} (hη : η≤factorDecayRate/1024) :
    (∑k∈K,∑h∈H,Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j μ ν k h r)≤
      (4*(2:ℝ)^r*Real.exp (factorDecayRate/4)*responseOrder r)*coefficientBudget^2 := by
  apply pairMajorant_weighted_of_absorption
  intro k h
  have hm : (4*η)*(pairCost k h:ℝ)≤(factorDecayRate/256)*(pairCost k h:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (pairCost k h))]
  dsimp only [pairCost] at *
  push_cast at *
  nlinarith only [hm,factorDecayRate_pos.le,
    mul_nonneg factorDecayRate_pos.le (Nat.cast_nonneg (length k): (0:ℝ)≤length k),
    mul_nonneg factorDecayRate_pos.le (Nat.cast_nonneg (length h): (0:ℝ)≤length h)]


def pairBudget (r : ℕ) : ℝ :=
  (4*(2:ℝ)^r*Real.exp (factorDecayRate/4)*responseOrder r)*coefficientBudget^2

/-- The coefficient reserve with one extra constant exponential allows
an exponent of `factorDecayRate/32` per unit of path cost. -/
lemma pairMajorant_weighted_wide (j : ℕ) (μ ν : Fin 4) (K H : Finset Offset) (r : ℕ)
    {η : ℝ} (hη : η≤factorDecayRate/128) :
    (∑k∈K,∑h∈H,Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j μ ν k h r)≤
      Real.exp (factorDecayRate/8)*pairBudget r := by
  have hh := pairMajorant_weighted_of_absorption j μ ν K H r (η:=η) (c:=3*factorDecayRate/8)
    (fun k h => by
      have hm : (4*η)*(pairCost k h:ℝ)≤(factorDecayRate/32)*(pairCost k h:ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (pairCost k h))]
      dsimp only [pairCost] at *
      push_cast at *
      nlinarith only [hm,factorDecayRate_pos.le,
        mul_nonneg factorDecayRate_pos.le (Nat.cast_nonneg (length k): (0:ℝ)≤length k),
        mul_nonneg factorDecayRate_pos.le (Nat.cast_nonneg (length h): (0:ℝ)≤length h)])
  refine hh.trans_eq ?_
  unfold pairBudget
  rw [show 3*factorDecayRate/8=factorDecayRate/8+factorDecayRate/4 by ring, Real.exp_add]
  ring

lemma pairBudget_pos (r : ℕ) : 0<pairBudget r := by
  unfold pairBudget
  positivity [WilsonKineticResponse.responseOrder_pos r,coefficientBudget_pos]

lemma pairBudget_le (r : ℕ) (hr : r≤3) : pairBudget r≤WilsonKineticResponse.pairResponseBudget r := by
  unfold pairBudget
  have hc:=WilsonKineticWindingSources.coefficientBudget_le_quarter
  have hk:=WilsonKineticResponse.kernelBudget_nonneg
  have hsq : 16*coefficientBudget^2≤WilsonKineticResponse.kernelBudget^2 := by
    have hh:=pow_le_pow_left₀ (show 0≤4*coefficientBudget by positivity [coefficientBudget_pos])
      (show 4*coefficientBudget≤WilsonKineticResponse.kernelBudget by linarith only [hc]) 2
    nlinarith only [hh]
  have hp : (2:ℝ)^r≤8:=by
    have hh:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hr
    norm_num only [show (2:ℝ)^3=8 by norm_num] at hh
    exact hh
  have hcoef : (4*(2:ℝ)^r)*coefficientBudget^2≤2*WilsonKineticResponse.kernelBudget^2 := by
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hp (sq_nonneg coefficientBudget)]
  have hh:=mul_le_mul_of_nonneg_right hcoef
    (show 0≤Real.exp (factorDecayRate/4)*responseOrder r by positivity [WilsonKineticResponse.responseOrder_pos r])
  calc
    _=(4*(2:ℝ)^r*coefficientBudget^2)*(Real.exp (factorDecayRate/4)*responseOrder r):=by ring
    _≤2*WilsonKineticResponse.kernelBudget^2*(Real.exp (factorDecayRate/4)*responseOrder r):=hh
    _=_:=by unfold WilsonKineticResponse.pairResponseBudget WilsonKineticResponse.kernelBudget;ring

lemma pairMajorant_weighted_le (j : ℕ) (μ ν : Fin 4) (K H : Finset Offset) (r : ℕ)
    (hr : r≤3) {η : ℝ} (hη : η≤factorDecayRate/1024) :
    (∑k∈K,∑h∈H,Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j μ ν k h r)≤
      WilsonKineticResponse.pairResponseBudget r :=
  (pairMajorant_weighted j μ ν K H r hη).trans (pairBudget_le r hr)


def integerPairEdges {n : ℕ} (p : Plaquette 4 n) (k h : Offset) : Finset (Link 4 n):=
  integerBasedEdges p k ∪ integerBasedEdges p h

lemma integerPairEdges_card {n : ℕ} (p : Plaquette 4 n) (k h : Offset) :
    (integerPairEdges p k h).card≤pairCost k h := by
  have hh:=(card_union_le (integerBasedEdges p k) (integerBasedEdges p h)).trans
    (Nat.add_le_add (card_integerBasedEdges_le p k) (card_integerBasedEdges_le p h))
  dsimp only [integerPairEdges,pairCost]
  omega

lemma integerPairEdges_translate {n : ℕ} (a : Site 4 n) (p : Plaquette 4 n) (k h : Offset) :
    integerPairEdges (a+p.1,p.2) k h=(integerPairEdges p k h).image (WilsonKineticLocality.translateLink a) := by
  simp only [integerPairEdges,integerBasedEdges_translate,Finset.image_union]

lemma integerPairEdges_network {n : ℕ} (p : Plaquette 4 n) (k h : Offset) :
    ∃S : Finset (Link 4 n),integerPairEdges p k h⊆S ∧ (p.1,(0:Fin 4))∈S ∧
      Mettapedia.Combinatorics.PolymerGas.TreeNetwork S (pairCost k h:ℝ) := by
  obtain ⟨S,hS,hx,hy,hs⟩:=integerBasedEdges_network p k
  obtain ⟨Q,hQ,hxQ,hyQ,hq⟩:=integerBasedEdges_network p h
  refine ⟨S∪Q,Finset.union_subset_union hS hQ,Finset.mem_union_left _ hx,?_⟩
  have hj : Mettapedia.Combinatorics.PolymerGas.TreeNetwork (S∪Q)
      (((length k:ℝ)+4)+((length h:ℝ)+4)) := by
    simpa only [dist_self,add_zero] using Mettapedia.Combinatorics.PolymerGas.TreeNetwork.join hs hq
      (p.1,(0:Fin 4)) (p.1,(0:Fin 4)) hy hxQ
  apply hj.enlarge
  dsimp only [pairCost]
  push_cast
  nlinarith only [(Nat.cast_nonneg (length k): (0:ℝ)≤length k),(Nat.cast_nonneg (length h): (0:ℝ)≤length h)]

lemma integerPairEdges_distance {n : ℕ} (p : Plaquette 4 n) (k h : Offset)
    (e : Link 4 n) (he : e∈integerPairEdges p k h) : dist e (p.1,(0:Fin 4))≤(pairCost k h:ℝ) := by
  obtain ⟨S,hS,hp,hs⟩:=integerPairEdges_network p k h
  exact hs.dist_le (hS he) hp

lemma integerPair_translation_count {n : ℕ} (pl : Plane 4) (k h : Offset) (e : Link 4 n) :
    (∑x : Site 4 n,if e∈integerPairEdges (x,pl) k h then (1:ℝ) else 0)≤(pairCost k h:ℝ) := by
  have ht (x : Site 4 n) : integerPairEdges (x,pl) k h=
      (integerPairEdges ((0:Site 4 n),pl) k h).image (WilsonKineticLocality.translateLink x) := by
    simpa only [add_zero] using integerPairEdges_translate x ((0:Site 4 n),pl) k h
  have hc:=WilsonKineticLocality.sum_translation_incidence_le (integerPairEdges ((0:Site 4 n),pl) k h) e
  simp only [←ht] at hc
  exact hc.trans (by exact_mod_cast integerPairEdges_card ((0:Site 4 n),pl) k h)

def pairRootSupport (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (k h : Offset) : Finset (RootIndex n):=
  (integerPairEdges p k h).biUnion (rootSupport n)

lemma mem_pairRootSupport (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (k h : Offset) (i : RootIndex n) :
    i∈pairRootSupport n p k h ↔ rootLink n i∈integerPairEdges p k h := by
  simp only [pairRootSupport,Finset.mem_biUnion,mem_rootSupport]
  constructor
  · rintro ⟨e,he,hie⟩;simpa only [hie] using he
  · intro hi;exact ⟨rootLink n i,hi,rfl⟩

lemma pairRootSupport_card (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    (pairRootSupport n p k h).card≤pairCost k h := by
  apply (card_biUnion_le).trans
  have hh : (∑e∈integerPairEdges p k h,(rootSupport n e).card)≤(integerPairEdges p k h).card := by
    apply (sum_le_sum (fun e _=>card_rootSupport_le n e)).trans_eq
    simp
  exact hh.trans (integerPairEdges_card p k h)

lemma pairTerm_depends (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) (k h : Offset)
    (A C : Tangent n) (hAC : ∀i∈pairRootSupport n p k h,A i=C i) :
    pairTerm n j V p k h A=pairTerm n j V p k h C := by
  have he (e : Link 4 (doubleIndex n)) (he : e∈integerPairEdges p k h) :
      rootedChart n V A e=rootedChart n V C e := by
    apply rootedSection_depends
    intro i hi
    exact congrArg expChart (hAC i (mem_biUnion.mpr ⟨e,he,hi⟩))
  have hk:=integerBased_depends (rootedChart n V A) (rootedChart n V C) p k
    (fun e hE=>he e (mem_union_left _ hE))
  have hh:=integerBased_depends (rootedChart n V A) (rootedChart n V C) p h
    (fun e hE=>he e (mem_union_right _ hE))
  simp only [pairTerm,hk,hh]

lemma pairTerm_hessian_local (n j : ℕ) (V : Field n) (B A : Tangent n) (hB : ∀i,‖B i‖≤1)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    |iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B ![A,A]|≤
      (9*pairMajorant j p.2.1.1 p.2.1.2 k h 2)*(∑i∈pairRootSupport n p k h,‖A i‖^2) := by
  let S:=pairRootSupport n p k h
  let P:=WilsonConditionalThird.projectSupport n S
  let F:=pairTerm n j V p k h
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
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 2 F (P B)).le_opNorm (fun i : Fin 2=>P (![A,A] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hp : ‖P A‖*‖P A‖≤∑i∈S,‖A i‖^2 := by
    simpa only [←sq] using WilsonConditionalThird.projectSupport_square n S A
  exact hh.trans ((mul_le_mul hbound hp (by positivity) (mul_nonneg (by norm_num) (pairMajorant_nonneg _ _ _ _ _ _))).trans_eq (by ring))



private lemma integerPair_incidence_of_row (n j : ℕ) (K H : Finset Offset) (r : ℕ)
    {η M : ℝ} (hrow : ∀ μ ν : Fin 4,
      (∑k∈K,∑h∈H,Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j μ ν k h (r+1))≤M)
    (e : Link 4 (doubleIndex n)) :
    (∑p : Plaquette 4 (doubleIndex n),∑k∈K,∑h∈H,if e∈integerPairEdges p k h then
      Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r else 0)≤
      6*M := by
  have hplane (pl : Plane 4) :
      (∑x : Site 4 (doubleIndex n),∑k∈K,∑h∈H,if e∈integerPairEdges (x,pl) k h then
        Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j pl.1.1 pl.1.2 k h r else 0)≤
      M := by
    have heq : (∑x : Site 4 (doubleIndex n),∑k∈K,∑h∈H,if e∈integerPairEdges (x,pl) k h then
        Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j pl.1.1 pl.1.2 k h r else 0)=
        ∑k∈K,∑h∈H,∑x : Site 4 (doubleIndex n),if e∈integerPairEdges (x,pl) k h then
        Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j pl.1.1 pl.1.2 k h r else 0 := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    rw [heq]
    apply (sum_le_sum (fun k (_ : k∈K)=>sum_le_sum (fun h (_ : h∈H)=>show
      (∑x : Site 4 (doubleIndex n),if e∈integerPairEdges (x,pl) k h then
        Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j pl.1.1 pl.1.2 k h r else 0)≤
        Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j pl.1.1 pl.1.2 k h (r+1) from ?_))).trans
      (hrow pl.1.1 pl.1.2)
    let w:=Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j pl.1.1 pl.1.2 k h r
    have hw : 0≤w:=by dsimp only [w];positivity [pairMajorant_nonneg j pl.1.1 pl.1.2 k h r]
    have he (x : Site 4 (doubleIndex n)) : (if e∈integerPairEdges (x,pl) k h then w else 0)=
        w*(if e∈integerPairEdges (x,pl) k h then 1 else 0) := by split_ifs <;> ring
    change (∑x : Site 4 (doubleIndex n),if e∈integerPairEdges (x,pl) k h then w else 0)≤_
    simp_rw [he]
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left (integerPair_translation_count pl k h e) hw).trans_eq
    dsimp only [w,pairMajorant]
    rw [pow_succ]
    ring
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply (sum_le_sum (fun pl _=>hplane pl)).trans_eq
  simp only [sum_const,card_univ,show Fintype.card (Plane 4)=6 by decide,Nat.cast_ofNat,nsmul_eq_mul]

lemma integerPair_incidence_all (n j : ℕ) (K H : Finset Offset) (r : ℕ)
    {η : ℝ} (hη : η≤factorDecayRate/1024) (e : Link 4 (doubleIndex n)) :
    (∑p : Plaquette 4 (doubleIndex n),∑k∈K,∑h∈H,if e∈integerPairEdges p k h then
      Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r else 0)≤
      6*pairBudget (r+1) := by
  exact integerPair_incidence_of_row n j K H r
    (fun μ ν => pairMajorant_weighted j μ ν K H (r+1) hη) e

lemma integerPair_incidence (n j : ℕ) (K H : Finset Offset) (r : ℕ) (hr : r≤2)
    {η : ℝ} (hη : η≤factorDecayRate/1024) (e : Link 4 (doubleIndex n)) :
    (∑p : Plaquette 4 (doubleIndex n),∑k∈K,∑h∈H,if e∈integerPairEdges p k h then
      Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r else 0)≤
      6*WilsonKineticResponse.pairResponseBudget (r+1) := by
  apply (integerPair_incidence_all n j K H r hη e).trans
  exact mul_le_mul_of_nonneg_left (pairBudget_le (r+1) (by omega)) (by norm_num : (0:ℝ)≤6)

lemma sum_cutoff_pairs (n : ℕ) (K H : Finset Offset)
    (f : Plaquette 4 (doubleIndex n)→Offset→Offset→ℝ) :
    (∑a : Plaquette 4 (doubleIndex n) × K × H,f a.1 a.2.1 a.2.2)=
      ∑p,∑k∈K,∑h∈H,f p k h := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  change (∑k : K,∑h : H,f p k h)=_
  have hk := Finset.sum_coe_sort K (fun k => ∑h : H,f p k h)
  have hh (k : Offset) := Finset.sum_coe_sort H (fun h => f p k h)
  exact hk.trans (sum_congr rfl (fun k _ => hh k))

private lemma selected_pair_mass_of_row (n j : ℕ) (K H : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ)
    {η M : ℝ} (hrow : ∀ μ ν : Fin 4,
      (∑k∈K,∑h∈H,Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j μ ν k h (r+1))≤M)
    (a : RootIndex n→ℝ) (ha : ∀i,0≤a i) :
    (∑p∈T,∑k∈K,∑h∈H,
      (Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r)*
        (∑i∈pairRootSupport n p k h,a i))≤
      (6*M)*(∑i,a i) := by
  let F:=Plaquette 4 (doubleIndex n) × K × H
  let S:=fun f : F=>pairRootSupport n f.1 f.2.1.val f.2.2.val
  let c:=fun f : F=>if f.1∈T then Real.exp (4*η*(pairCost f.2.1.val f.2.2.val:ℝ))*
      pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1.val f.2.2.val r else 0
  have hinc (i : RootIndex n) : (∑f : F,if i∈S f then c f else 0)≤
      6*M := by
    have hh (f : F) : (if i∈S f then c f else 0)≤
        if rootLink n i∈integerPairEdges f.1 f.2.1.val f.2.2.val then
          Real.exp (4*η*(pairCost f.2.1.val f.2.2.val:ℝ))*
            pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1.val f.2.2.val r else 0 := by
      dsimp only [S,c]
      simp only [mem_pairRootSupport]
      split_ifs <;> first | exact le_rfl | positivity [pairMajorant_nonneg j f.1.2.1.1 f.1.2.1.2 f.2.1.val f.2.2.val r]
    apply (sum_le_sum (fun f _=>hh f)).trans
    change (∑f : Plaquette 4 (doubleIndex n) × K × H,
      if rootLink n i∈integerPairEdges f.1 f.2.1 f.2.2 then
        Real.exp (4*η*(pairCost f.2.1 f.2.2:ℝ))*pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1 f.2.2 r else 0)≤_
    rw [sum_cutoff_pairs n K H (fun p k h=>if rootLink n i∈integerPairEdges p k h then
      Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r else 0)]
    exact integerPair_incidence_of_row n j K H r hrow (rootLink n i)
  have hh:=weighted_support_sum_le S c a ha hinc
  change (∑f : Plaquette 4 (doubleIndex n) × K × H,
    (if f.1∈T then Real.exp (4*η*(pairCost f.2.1 f.2.2:ℝ))*
      pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1 f.2.2 r else 0)*
      (∑i∈pairRootSupport n f.1 f.2.1 f.2.2,a i))≤_ at hh
  rw [sum_cutoff_pairs n K H (fun p k h=>(if p∈T then Real.exp (4*η*(pairCost k h:ℝ))*
    pairMajorant j p.2.1.1 p.2.1.2 k h r else 0)*(∑i∈pairRootSupport n p k h,a i))] at hh
  simpa [ite_mul,Finset.sum_ite_irrel] using hh

lemma selected_pair_mass_all (n j : ℕ) (K H : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ)
    {η : ℝ} (hη : η≤factorDecayRate/1024) (a : RootIndex n→ℝ) (ha : ∀i,0≤a i) :
    (∑p∈T,∑k∈K,∑h∈H,
      (Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r)*
        (∑i∈pairRootSupport n p k h,a i))≤
      (6*pairBudget (r+1))*(∑i,a i) := by
  exact selected_pair_mass_of_row n j K H T r
    (fun μ ν=>pairMajorant_weighted j μ ν K H (r+1) hη) a ha

lemma selected_pair_mass_wide (n j : ℕ) (K H : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (hr : r≤2)
    {η : ℝ} (hη : η≤factorDecayRate/128) (a : RootIndex n→ℝ) (ha : ∀i,0≤a i) :
    (∑p∈T,∑k∈K,∑h∈H,
      (Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r)*
        (∑i∈pairRootSupport n p k h,a i))≤
      (6*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget (r+1))*(∑i,a i) := by
  have hh := selected_pair_mass_of_row n j K H T r
    (fun μ ν=>pairMajorant_weighted_wide j μ ν K H (r+1) hη) a ha
  rw [← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pairBudget_le (r+1) (by omega)) (by positivity))
    (sum_nonneg (fun i _=>ha i)))

lemma selected_pair_mass (n j : ℕ) (K H : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (hr : r≤2)
    {η : ℝ} (hη : η≤factorDecayRate/1024) (a : RootIndex n→ℝ) (ha : ∀i,0≤a i) :
    (∑p∈T,∑k∈K,∑h∈H,
      (Real.exp (4*η*(pairCost k h:ℝ))*pairMajorant j p.2.1.1 p.2.1.2 k h r)*
        (∑i∈pairRootSupport n p k h,a i))≤
      (6*WilsonKineticResponse.pairResponseBudget (r+1))*(∑i,a i) := by
  apply (selected_pair_mass_all n j K H T r hη a ha).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pairBudget_le (r+1) (by omega)) (by norm_num : (0:ℝ)≤6))
    (sum_nonneg (fun i _=>ha i))

lemma cutoffEnergy_hessian_bound (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀i,‖B i‖≤1) :
    |fderiv ℝ (fderiv ℝ (cutoffEnergy n j K V T)) B A A|≤
      WilsonConditionalReference.referenceHessianBudget*mass A := by
  rw [cutoffEnergy_pairs]
  have he : fderiv ℝ (fderiv ℝ (fun X : Tangent n=>
        wilsonReserve*WilsonConditionalSources.selectedEnergy n V T X+
        ∑p∈T,∑k∈K,∑h∈K,pairTerm n j V p k h X)) B A A=
      wilsonReserve*fderiv ℝ (fderiv ℝ (WilsonConditionalSources.selectedEnergy n V T)) B A A+
        ∑p∈T,∑k∈K,∑h∈K,iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B ![A,A] := by
    rw [hessian_add _ _ ((contDiff_const.mul (WilsonConditionalSources.contDiff_selectedEnergy n V T)).of_le (by simp))
      ((ContDiff.sum (fun p _=>ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pairTerm_smooth n j V p k h)))).of_le (by simp)),
      hessian_const_mul _ _ ((WilsonConditionalSources.contDiff_selectedEnergy n V T).of_le (by simp))]
    congr 1
    rw [hessian_finset_sum _ _ (fun p=>(ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pairTerm_smooth n j V p k h))).of_le (by simp))]
    apply sum_congr rfl
    intro p _
    rw [hessian_finset_sum _ _ (fun k=>(ContDiff.sum (fun h _=>pairTerm_smooth n j V p k h)).of_le (by simp))]
    apply sum_congr rfl
    intro k _
    rw [hessian_finset_sum _ _ (fun h=>(pairTerm_smooth n j V p k h).of_le (by simp))]
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [he]
  have hw:=WilsonConditionalSources.selectedEnergy_hessian_bound n V T B A hB
  have hp : |∑p∈T,∑k∈K,∑h∈K,iteratedFDeriv ℝ 2 (pairTerm n j V p k h) B ![A,A]|≤
      54*WilsonKineticResponse.pairResponseBudget 3*mass A := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pairTerm_hessian_local n j V B A hB p k h)))))).trans
    have hh:=selected_pair_mass n j K K T 2 (by norm_num)
      (η:=0) (by positivity [factorDecayRate_pos]) (fun i=>‖A i‖^2) (fun _=>sq_nonneg _)
    simp only [mul_zero,zero_mul,Real.exp_zero,one_mul] at hh
    have hh':=mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤9)
    simp_rw [mul_assoc,←mul_sum]
    exact hh'.trans_eq (by unfold mass;ring)
  have hw' : |wilsonReserve*fderiv ℝ (fderiv ℝ (WilsonConditionalSources.selectedEnergy n V T)) B A A|≤wilsonReserve*(9648*mass A) := by
    simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le
  have hh:=(abs_add_le _ _).trans (add_le_add hw' hp)
  apply hh.trans_eq
  unfold WilsonConditionalReference.referenceHessianBudget
  ring


lemma summable_pairMajorant (j : ℕ) (μ ν : Fin 4) (r : ℕ) :
    Summable (fun a : Offset×Offset=>pairMajorant j μ ν a.1 a.2 r) := by
  apply summable_of_sum_le (f:=fun a : Offset×Offset=>pairMajorant j μ ν a.1 a.2 r) (fun a=>pairMajorant_nonneg j μ ν a.1 a.2 r)
    (c:=(4*(2:ℝ)^r*Real.exp (factorDecayRate/4)*responseOrder r)*coefficientBudget^2)
  intro S
  have hs : S⊆S.image Prod.fst ×ˢ S.image Prod.snd:=Finset.subset_product
  have hh:=sum_le_sum_of_subset_of_nonneg hs
    (fun a _ _=>pairMajorant_nonneg j μ ν a.1 a.2 r)
  apply hh.trans
  rw [Finset.sum_product]
  simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul] using
    pairMajorant_weighted j μ ν (S.image Prod.fst) (S.image Prod.snd) r
      (η:=0) (by positivity [factorDecayRate_pos])

lemma pair_series_smooth (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) :
    ContDiffOn ℝ ∞ (fun A : Tangent n=>∑'a : Offset×Offset,pairTerm n j V p a.1 a.2 A)
      (Metric.ball 0 1) := by
  apply Mettapedia.Analysis.LocalSmoothSeries.contDiffOn_tsum
    (v:=fun r (a : Offset×Offset)=>3^r*pairMajorant j p.2.1.1 p.2.1.2 a.1 a.2 r)
    (fun a : Offset×Offset=>(pairTerm_smooth n j V p a.1 a.2).of_le (by simp))
    Metric.isOpen_ball (convex_ball 0 1).isPreconnected
    (x₀:=0) (Metric.mem_ball_self (by norm_num))
    (fun r=>(summable_pairMajorant j p.2.1.1 p.2.1.2 r).mul_left _)
  intro r a A hA
  exact pairTerm_response n j V A
    (fun i=>(norm_le_pi_norm A i).trans ((by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<1).le)) p a.1 a.2 r

lemma pair_series_response (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (r : ℕ) (A : Tangent n) (hA : ‖A‖<1) :
    iteratedFDeriv ℝ r (fun X : Tangent n=>∑'a : Offset×Offset,pairTerm n j V p a.1 a.2 X) A=
      ∑'a : Offset×Offset,iteratedFDeriv ℝ r (pairTerm n j V p a.1 a.2) A := by
  apply Mettapedia.Analysis.LocalSmoothSeries.iteratedFDeriv_tsum_on r
    (v:=fun r (a : Offset×Offset)=>3^r*pairMajorant j p.2.1.1 p.2.1.2 a.1 a.2 r)
    (fun a : Offset×Offset=>(pairTerm_smooth n j V p a.1 a.2).of_le (by simp))
    Metric.isOpen_ball (convex_ball 0 1).isPreconnected
    (x₀:=0) (Metric.mem_ball_self (by norm_num))
    (fun r=>(summable_pairMajorant j p.2.1.1 p.2.1.2 r).mul_left _)
    ?_ (by simpa only [Metric.mem_ball,dist_zero_right] using hA)
  intro r a B hB
  exact pairTerm_response n j V B
    (fun i=>(norm_le_pi_norm B i).trans ((by simpa only [Metric.mem_ball,dist_zero_right] using hB : ‖B‖<1).le)) p a.1 a.2 r

lemma summable_pair_response (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (r : ℕ) (A : Tangent n) (hA : ∀i,‖A i‖≤1) :
    Summable (fun a : Offset×Offset=>iteratedFDeriv ℝ r (pairTerm n j V p a.1 a.2) A) :=
  Summable.of_norm_bounded ((summable_pairMajorant j p.2.1.1 p.2.1.2 r).mul_left (3^r))
    (fun a=>pairTerm_response n j V A hA p a.1 a.2 r)

lemma pair_series_eq_rows (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (A : Tangent n) (hA : ∀i,‖A i‖≤1) :
    (∑'a : Offset×Offset,pairTerm n j V p a.1 a.2 A)=
      (1/2:ℝ)*(‖integerRow j (rootedChart n V A) p false‖^2+
        ‖integerRow j (rootedChart n V A) p true‖^2) := by
  have hsum : Summable (fun a : Offset×Offset=>pairTerm n j V p a.1 a.2 A) := by
    apply Summable.of_norm_bounded (summable_pairMajorant j p.2.1.1 p.2.1.2 0)
    intro a
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using pairTerm_response n j V A hA p a.1 a.2 0
  have hs:=hsum.hasSum.comp (Filter.tendsto_finsetProd_atTop.comp Filter.tendsto_atTop_diagonal)
  have he (K : Finset Offset) : (∑a∈K×ˢK,pairTerm n j V p a.1 a.2 A)=
      (1/2:ℝ)*(‖cutoffRow n j K V p false A‖^2+‖cutoffRow n j K V p true A‖^2) := by
    rw [Finset.sum_product,row_square_eq,row_square_eq]
    unfold pairTerm pairCoefficient
    simp only [add_mul,mul_add,sum_add_distrib]
    ring_nf
    simp only [←sum_mul]
  have ht:=(((cutoffRow_tendsto n j V p false A).norm.pow 2).add
    ((cutoffRow_tendsto n j V p true A).norm.pow 2)).const_mul (1/2:ℝ)
  apply tendsto_nhds_unique hs
  simpa only [Function.comp_def,he] using ht

lemma integerEnergy_pair_series (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (hA : ∀i,‖A i‖≤1) :
    integerEnergy j T (rootedChart n V A)=wilsonReserve*WilsonConditionalSources.selectedEnergy n V T A+
      ∑p∈T,∑'a : Offset×Offset,pairTerm n j V p a.1 a.2 A := by
  unfold integerEnergy WilsonConditionalSources.selectedEnergy
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [pair_series_eq_rows n j V p A hA]
  rfl

lemma integerEnergy_smooth (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiffOn ℝ ∞ (fun A : Tangent n=>integerEnergy j T (rootedChart n V A)) (Metric.ball 0 1) := by
  have hh : ContDiffOn ℝ ∞ (fun A : Tangent n=>
    wilsonReserve*WilsonConditionalSources.selectedEnergy n V T A+
      ∑p∈T,∑'a : Offset×Offset,pairTerm n j V p a.1 a.2 A) (Metric.ball 0 1):=
    ((contDiff_const.mul (WilsonConditionalSources.contDiff_selectedEnergy n V T)).of_le (by simp)).contDiffOn.add
      (ContDiffOn.sum (fun p _=>pair_series_smooth n j V p))
  apply hh.congr
  intro A hA
  exact integerEnergy_pair_series n j V T A
    (fun i=>(norm_le_pi_norm A i).trans ((by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<1).le))


lemma cutoffEnergy_response (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (B : Tangent n) :
    iteratedFDeriv ℝ r (cutoffEnergy n j K V T) B=
      wilsonReserve • iteratedFDeriv ℝ r (WilsonConditionalSources.selectedEnergy n V T) B+
        ∑p∈T,∑k∈K,∑h∈K,iteratedFDeriv ℝ r (pairTerm n j V p k h) B := by
  rw [cutoffEnergy_pairs]
  rw [fun_iteratedFDeriv_add_apply
    ((contDiff_const.mul (WilsonConditionalSources.contDiff_selectedEnergy n V T)).of_le (by simp)).contDiffAt
    ((ContDiff.sum (fun p _=>ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pairTerm_smooth n j V p k h)))).of_le (by simp)).contDiffAt]
  rw [show (fun X : Tangent n=>wilsonReserve*WilsonConditionalSources.selectedEnergy n V T X)=
    (fun X : Tangent n=>wilsonReserve • WilsonConditionalSources.selectedEnergy n V T X) from rfl,
    iteratedFDeriv_const_smul_apply' ((WilsonConditionalSources.contDiff_selectedEnergy n V T).of_le (by simp)).contDiffAt]
  congr 1
  rw [iteratedFDeriv_fun_sum_apply (fun p _=>
    ((ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pairTerm_smooth n j V p k h))).of_le (by simp)).contDiffAt)]
  apply sum_congr rfl
  intro p _
  rw [iteratedFDeriv_fun_sum_apply (fun k _=>
    ((ContDiff.sum (fun h _=>pairTerm_smooth n j V p k h)).of_le (by simp)).contDiffAt)]
  apply sum_congr rfl
  intro k _
  exact iteratedFDeriv_fun_sum_apply (fun h _=>(pairTerm_smooth n j V p k h).of_le (by simp) |>.contDiffAt)

lemma integerEnergy_response (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (B : Tangent n) (hB : ‖B‖<1) :
    iteratedFDeriv ℝ r (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) B=
      wilsonReserve • iteratedFDeriv ℝ r (WilsonConditionalSources.selectedEnergy n V T) B+
        ∑p∈T,∑'a : Offset×Offset,iteratedFDeriv ℝ r (pairTerm n j V p a.1 a.2) B := by
  let F:=fun X : Tangent n=>wilsonReserve*WilsonConditionalSources.selectedEnergy n V T X+
    ∑p∈T,∑'a : Offset×Offset,pairTerm n j V p a.1 a.2 X
  have hBe : B∈Metric.ball (0 : Tangent n) 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hB
  have he : (fun X : Tangent n=>integerEnergy j T (rootedChart n V X))=ᶠ[𝓝 B] F := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hBe] with X hX
    exact integerEnergy_pair_series n j V T X
      (fun i=>(norm_le_pi_norm X i).trans ((by simpa only [Metric.mem_ball,dist_zero_right] using hX : ‖X‖<1).le))
  rw [(he.iteratedFDeriv ℝ r).eq_of_nhds]
  have hs (p : Plaquette 4 (doubleIndex n)) : ContDiffAt ℝ r
      (fun X : Tangent n=>∑'a : Offset×Offset,pairTerm n j V p a.1 a.2 X) B :=
    ((pair_series_smooth n j V p).of_le (by simp) B hBe).contDiffAt (Metric.isOpen_ball.mem_nhds hBe)
  dsimp only [F]
  rw [fun_iteratedFDeriv_add_apply
    ((contDiff_const.mul (WilsonConditionalSources.contDiff_selectedEnergy n V T)).of_le (by simp)).contDiffAt
    (ContDiffAt.sum (fun p _=>hs p))]
  rw [show (fun X : Tangent n=>wilsonReserve*WilsonConditionalSources.selectedEnergy n V T X)=
    (fun X : Tangent n=>wilsonReserve • WilsonConditionalSources.selectedEnergy n V T X) from rfl,
    iteratedFDeriv_const_smul_apply' ((WilsonConditionalSources.contDiff_selectedEnergy n V T).of_le (by simp)).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun p _=>hs p)]
  congr 1
  apply sum_congr rfl
  intro p _
  exact pair_series_response n j V p r B hB

lemma cutoffEnergy_responses_tendsto (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (B : Tangent n) (hB : ‖B‖<1) :
    Tendsto (fun K : Finset Offset=>iteratedFDeriv ℝ r (cutoffEnergy n j K V T) B) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) B)) := by
  simp_rw [cutoffEnergy_response,integerEnergy_response n j V T r B hB]
  apply tendsto_const_nhds.add
  apply tendsto_finsetSum
  intro p _
  have hs:=(summable_pair_response n j V p r B
    (fun i=>(norm_le_pi_norm B i).trans hB.le)).hasSum.comp
      (Filter.tendsto_finsetProd_atTop.comp Filter.tendsto_atTop_diagonal)
  simpa only [Function.comp_def,Finset.sum_product] using hs

lemma integerEnergy_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ‖B‖<1) :
    |fderiv ℝ (fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X))) B A A|≤
      WilsonConditionalReference.referenceHessianBudget*mass A := by
  have ht := (continuous_eval_const ![A,A]).tendsto _ |>.comp
    (cutoffEnergy_responses_tendsto n j V T 2 B hB)
  have hh := ht.abs
  simp only [Function.comp_def,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  exact le_of_tendsto hh (Filter.Eventually.of_forall (fun K=>
    cutoffEnergy_hessian_bound n j K V T B A (fun i=>(norm_le_pi_norm B i).trans hB.le)))
end Mettapedia.QuantumTheory.YangMills.WilsonConditionalWinding
