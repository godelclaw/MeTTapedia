/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingSource
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSpatial

/-!
# Full-group increments of the complete Wilson winding source

The root rotations are actual left group multiplications on independent
fine links. At every group background the complete integer-path source
has second response at most `referenceHessianBudget * mass A`. At a
background with plaquette chords at most theta, its first response is at
most `referenceForceBudget * theta * sum (norm A_i)`. Integer paths retain
repetitions, orientation and winding; their coefficients are summed before
any volume is chosen.

Finite smooth cutoffs and exact one-parameter group translations give a
Taylor estimate without restricting the changed group variables to a
small chart. Every SU(2) element, including the antipode, has a logarithm
in the closed ball of radius pi. For a changed root patch S, the literal
frozen source rate therefore pays

  sigma * abs(E_T(U_changed) - E_T(U_base))
    <= (1/524352) * sum_{i in S} potential(u_i)
       + (centerGap/8) * theta^2 * card S.

Here `centerGap = 1/(pi^2*65544)`. All constants precede volume, reference
index, retained field and the independent source and root sets. At
`theta = p/sqrt(beta)`, the beta-scaled background debit is
`(centerGap/8)*p^2*card S`.

For the actual primitive Wilson conditional with `s >= 4*beta`, this
leaves seven eighths of its complete relative cost, including each
field-dependent Haar kernel normalizer. The resulting regional source
ratio retains both its original denominator and a tempered-cost numerator.
No bound on their ratio under a generated prior, replacement of the
reference minimum, or connected bad-region reconstruction is inferred.
The reference index is not nonlinear integration depth.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonWindingHaarIncrement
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

abbrev FineTangent (n : ℕ) := Link 4 (doubleIndex n)→Vector

def lift (n : ℕ) : SU2WilsonAveragedRooted.Tangent n→L[ℝ]FineTangent n :=
  ContinuousLinearMap.pi (rootCoordinateL n)

lemma lift_norm (n : ℕ) : ‖lift n‖≤1 := by
  apply (lift n).opNorm_le_bound zero_le_one
  intro A
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
  intro e
  change ‖rootCoordinateL n e A‖≤‖A‖
  have hh := mul_le_mul_of_nonneg_right (norm_rootCoordinateL_le n e) (norm_nonneg A)
  exact ((rootCoordinateL n e).le_opNorm A).trans (by simpa only [one_mul] using hh)

lemma lift_eq_extendFree (n : ℕ) (A : SU2WilsonAveragedRooted.Tangent n) :
    lift n A=extendFree n A := by
  change rootVectorL n A=extendFree n A
  exact WilsonCurrentSpatial.rootVectorL_eq_extendFree n A

def rotateRoot (n : ℕ) (u : RootConfig n) (A : SU2WilsonAveragedRooted.Tangent n) : RootConfig n :=
  fun i=>expChart (A i)*u i

def field (n : ℕ) (U : Field (doubleIndex n)) (A : SU2WilsonAveragedRooted.Tangent n) : Field (doubleIndex n) :=
  WilsonKineticResponse.rotate U (lift n A)

lemma field_eq_rootedSection (n : ℕ) (V : Field n) (u : RootConfig n)
    (A : SU2WilsonAveragedRooted.Tangent n) :
    field n (rootedSection n V u) A=rootedSection n V (rotateRoot n u A) := by
  rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise]
  funext e
  simp only [field,WilsonKineticResponse.rotate,Pi.mul_apply,lift_eq_extendFree]
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  · simp only [extendNoise_index,extendFree_index,expChart_zero,one_mul]
  · simp only [extendNoise_index,extendFree_index,rotateRoot,mul_assoc]
  · simp only [extendNoise_index,extendFree_index]
    split_ifs <;> simp only [expChart_zero,one_mul,rotateRoot,mul_assoc]

lemma integerChord_smooth (n : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) (k : Offset) :
    ContDiff ℝ ω (fun A : SU2WilsonAveragedRooted.Tangent n=>
      WilsonKineticCompletion.chord (integerBased (field n U A) p k)) := by
  have hh : ContDiff ℝ ω (fun A : FineTangent n=>
      WilsonKineticCompletion.chord (integerBased (WilsonKineticResponse.rotate U A) p k)) :=
    (WilsonKineticWinding.jet_integerBased U p k 0).1.sub contDiff_const
  exact hh.comp (lift n).contDiff

lemma integerChord_response_zero (n : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n))
    (k : Offset) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A : SU2WilsonAveragedRooted.Tangent n=>
      WilsonKineticCompletion.chord (integerBased (field n U A) p k)) 0‖≤
        2*(2*(length k:ℝ)+4)^r := by
  let f := fun A : FineTangent n=>WilsonKineticCompletion.chord (integerBased (WilsonKineticResponse.rotate U A) p k)
  have hf : ContDiff ℝ ω f := (WilsonKineticWinding.jet_integerBased U p k 0).1.sub contDiff_const
  change ‖iteratedFDeriv ℝ r (f ∘ lift n) 0‖≤_
  rw [(lift n).iteratedFDeriv_comp_right hf 0 (by simp),map_zero]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hprod : (∏_i : Fin r,‖lift n‖)≤1 := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _=>norm_nonneg (lift n)) (fun _ _=>lift_norm n)
  have hb := WilsonKineticWinding.integerChord_response U p k 0 r
  simp only [norm_zero,mul_zero,Real.exp_zero,mul_one] at hb
  exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans hb

lemma field_zero (n : ℕ) (U : Field (doubleIndex n)) : field n U 0=U := by
  funext e
  simp only [field,WilsonKineticResponse.rotate,map_zero,Pi.zero_apply,expChart_zero,one_mul]

lemma field_depends (n : ℕ) (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n))
    (A C : SU2WilsonAveragedRooted.Tangent n) (hAC : ∀i∈rootSupport n e,A i=C i) :
    field n U A e=field n U C e := by
  have he : rootedChart n (1 : Field n) A e=rootedChart n (1 : Field n) C e :=
    rootedSection_depends n 1 e _ _ (fun i hi=>congrArg expChart (hAC i hi))
  rw [rootedChart_word_form,rootedChart_word_form] at he
  simp only [referenceLift_one,Pi.one_apply,mul_one] at he
  change expChart (rootCoordinateL n e A)*U e=expChart (rootCoordinateL n e C)*U e
  rw [he]

def pair (n j : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) (k h : Offset)
    (A : SU2WilsonAveragedRooted.Tangent n) : ℝ :=
  ((1/2:ℝ)*pairCoefficient j p.2.1.1 p.2.1.2 k h)*
    ⟪WilsonKineticCompletion.chord (integerBased (field n U A) p k),
      WilsonKineticCompletion.chord (integerBased (field n U A) p h)⟫_ℝ

lemma pair_smooth (n j : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    ContDiff ℝ ω (pair n j U p k h) :=
  contDiff_const.mul ((integerChord_smooth n U p k).inner ℝ (integerChord_smooth n U p h))

lemma pair_response_zero (n j : ℕ) (U : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (pair n j U p k h) 0‖≤pairMajorant j p.2.1.1 p.2.1.2 k h r := by
  let f:=fun A : SU2WilsonAveragedRooted.Tangent n=>WilsonKineticCompletion.chord (integerBased (field n U A) p k)
  let g:=fun A : SU2WilsonAveragedRooted.Tangent n=>WilsonKineticCompletion.chord (integerBased (field n U A) p h)
  have hf : ContDiff ℝ ω f:=integerChord_smooth n U p k
  have hg : ContDiff ℝ ω g:=integerChord_smooth n U p h
  have hh:=SU2WilsonJets.norm_inner_jet_le hf hg (a:=2*(length k:ℝ)+4) (b:=2*(length h:ℝ)+4)
    (C:=2) (D:=2) (by positivity) (by positivity) (by norm_num) (by norm_num) 0
    (fun r=>by simpa only [mul_comm] using integerChord_response_zero n U p k r)
    (fun r=>by simpa only [mul_comm] using integerChord_response_zero n U p h r) r
  change ‖iteratedFDeriv ℝ r (fun A=>((1/2:ℝ)*pairCoefficient j p.2.1.1 p.2.1.2 k h) • ⟪f A,g A⟫_ℝ) 0‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((hf.inner ℝ hg).of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hb:=mul_le_mul (mul_le_mul_of_nonneg_left (pairCoefficient_abs j p.2.1.1 p.2.1.2 k h) (by norm_num : (0:ℝ)≤1/2))
    hh (norm_nonneg _) (by positivity)
  have hL : 2*(length k:ℝ)+4+(2*(length h:ℝ)+4)=(pairCost k h:ℝ) := by
    unfold pairCost
    push_cast
    ring
  rw [hL] at hb
  exact hb.trans_eq (by unfold pairMajorant;ring)

lemma pair_depends (n j : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) (k h : Offset)
    (A C : SU2WilsonAveragedRooted.Tangent n) (hAC : ∀i∈pairRootSupport n p k h,A i=C i) :
    pair n j U p k h A=pair n j U p k h C := by
  have he (e : Link 4 (doubleIndex n)) (he : e∈integerPairEdges p k h) : field n U A e=field n U C e := by
    apply field_depends
    intro i hi
    exact hAC i (mem_biUnion.mpr ⟨e,he,hi⟩)
  have hk:=integerBased_depends (field n U A) (field n U C) p k (fun e hE=>he e (mem_union_left _ hE))
  have hh:=integerBased_depends (field n U A) (field n U C) p h (fun e hE=>he e (mem_union_right _ hE))
  simp only [pair,hk,hh]

lemma pair_hessian_local (n j : ℕ) (U : Field (doubleIndex n)) (A : SU2WilsonAveragedRooted.Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    |iteratedFDeriv ℝ 2 (pair n j U p k h) 0 ![A,A]|≤
      pairMajorant j p.2.1.1 p.2.1.2 k h 2*(∑i∈pairRootSupport n p k h,‖A i‖^2) := by
  let S:=pairRootSupport n p k h
  let P:=WilsonConditionalThird.projectSupport n S
  let F:=pair n j U p k h
  have he : F=F ∘ P := by
    funext X
    apply pair_depends
    intro i hi
    change i∈S at hi
    simp only [P,WilsonConditionalThird.projectSupport_apply,hi,ite_true]
  have hd := P.iteratedFDeriv_comp_right (pair_smooth n j U p k h) 0 (i:=2) (by simp)
  rw [←he,P.map_zero] at hd
  change |iteratedFDeriv ℝ 2 F 0 ![A,A]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 2 F 0).le_opNorm (fun i : Fin 2=>P (![A,A] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hp : ‖P A‖*‖P A‖≤∑i∈S,‖A i‖^2 := by
    simpa only [←sq] using WilsonConditionalThird.projectSupport_square n S A
  exact hh.trans (mul_le_mul (pair_response_zero n j U p k h 2) hp (by positivity)
    (pairMajorant_nonneg _ _ _ _ _ _))

lemma field_smul_add (n : ℕ) (U : Field (doubleIndex n)) (A : SU2WilsonAveragedRooted.Tangent n) (s t : ℝ) :
    field n U ((s+t) • A)=field n (field n U (t • A)) (s • A) := by
  funext e
  simp only [field,WilsonKineticResponse.rotate,map_smul,Pi.smul_apply]
  rw [WilsonCycleResponse.expChart_line_add,mul_assoc]

lemma integerChord_response (n : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n))
    (k : Offset) (B : SU2WilsonAveragedRooted.Tangent n) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A : SU2WilsonAveragedRooted.Tangent n=>
      WilsonKineticCompletion.chord (integerBased (field n U A) p k)) B‖≤
        2*(2*(length k:ℝ)+4)^r*Real.exp ((2*(length k:ℝ)+4)*‖B‖) := by
  let f := fun A : FineTangent n=>WilsonKineticCompletion.chord (integerBased (WilsonKineticResponse.rotate U A) p k)
  have hf : ContDiff ℝ ω f := (WilsonKineticWinding.jet_integerBased U p k 0).1.sub contDiff_const
  change ‖iteratedFDeriv ℝ r (f ∘ lift n) B‖≤_
  rw [(lift n).iteratedFDeriv_comp_right hf B (by simp)]
  have hprod : (∏_i : Fin r,‖lift n‖)≤1 := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _=>norm_nonneg (lift n)) (fun _ _=>lift_norm n)
  have hb' := mul_le_mul_of_nonneg_right (lift_norm n) (norm_nonneg B)
  have hb := ((lift n).le_opNorm B).trans (by simpa only [one_mul] using hb')
  apply ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hprod)).trans
  exact (WilsonKineticWinding.integerChord_response U p k (lift n B) r).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (by positivity))) (by positivity))

lemma pair_response (n j : ℕ) (U : Field (doubleIndex n)) (B : SU2WilsonAveragedRooted.Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (pair n j U p k h) B‖≤
      pairMajorant j p.2.1.1 p.2.1.2 k h r*Real.exp ((pairCost k h:ℝ)*‖B‖) := by
  let f:=fun A : SU2WilsonAveragedRooted.Tangent n=>WilsonKineticCompletion.chord (integerBased (field n U A) p k)
  let g:=fun A : SU2WilsonAveragedRooted.Tangent n=>WilsonKineticCompletion.chord (integerBased (field n U A) p h)
  have hf : ContDiff ℝ ω f:=integerChord_smooth n U p k
  have hg : ContDiff ℝ ω g:=integerChord_smooth n U p h
  have hh:=SU2WilsonJets.norm_inner_jet_le hf hg (a:=2*(length k:ℝ)+4) (b:=2*(length h:ℝ)+4)
    (C:=2*Real.exp ((2*(length k:ℝ)+4)*‖B‖)) (D:=2*Real.exp ((2*(length h:ℝ)+4)*‖B‖))
    (by positivity) (by positivity) (by positivity) (by positivity) B
    (fun r=>by simpa only [mul_comm,mul_left_comm,mul_assoc] using integerChord_response n U p k B r)
    (fun r=>by simpa only [mul_comm,mul_left_comm,mul_assoc] using integerChord_response n U p h B r) r
  change ‖iteratedFDeriv ℝ r (fun A=>((1/2:ℝ)*pairCoefficient j p.2.1.1 p.2.1.2 k h) • ⟪f A,g A⟫_ℝ) B‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((hf.inner ℝ hg).of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hb:=mul_le_mul (mul_le_mul_of_nonneg_left (pairCoefficient_abs j p.2.1.1 p.2.1.2 k h) (by norm_num : (0:ℝ)≤1/2))
    hh (norm_nonneg _) (by positivity)
  apply hb.trans_eq
  have hL : (pairCost k h:ℝ)=2*(length k:ℝ)+4+(2*(length h:ℝ)+4) := by
    unfold pairCost
    push_cast
    ring
  have hE : Real.exp ((2*(length k:ℝ)+4)*‖B‖)*Real.exp ((2*(length h:ℝ)+4)*‖B‖)=
      Real.exp ((pairCost k h:ℝ)*‖B‖) := by
    rw [←Real.exp_add]
    congr 1
    rw [hL]
    ring
  unfold pairMajorant
  rw [←hE,hL]
  ring

lemma pair_eq_truncation (n j : ℕ) (U : Field (doubleIndex n)) (A : SU2WilsonAveragedRooted.Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (k h : Offset) :
    pair n j U p k h A=WilsonReferenceTruncation.pair j (field n U A) p false (k,h)+
      WilsonReferenceTruncation.pair j (field n U A) p true (k,h) := by
  unfold pair WilsonReferenceTruncation.pair WilsonReferenceTruncation.term pairCoefficient
  simp only [real_inner_smul_left,real_inner_smul_right]
  ring

lemma pair_series_eq_rows (n j : ℕ) (U : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) (A : SU2WilsonAveragedRooted.Tangent n) :
    (∑'a : Offset×Offset,pair n j U p a.1 a.2 A)=
      (1/2:ℝ)*(‖integerRow j (field n U A) p false‖^2+‖integerRow j (field n U A) p true‖^2) := by
  simp_rw [pair_eq_truncation]
  rw [Summable.tsum_add (WilsonReferenceTruncation.summable_pair j (field n U A) p false)
    (WilsonReferenceTruncation.summable_pair j (field n U A) p true),
    WilsonReferenceTruncation.tsum_pair,WilsonReferenceTruncation.tsum_pair]
  ring

private def radius : ℝ := WilsonKineticWinding.rotationRadius/4
private lemma radius_pos : 0<radius := div_pos WilsonKineticWinding.rotationRadius_pos (by norm_num)
private def seriesMajorant (j : ℕ) (μ ν : Fin 4) (r : ℕ) (a : Offset×Offset) : ℝ :=
  Real.exp ((factorDecayRate/256)*(pairCost a.1 a.2:ℝ))*pairMajorant j μ ν a.1 a.2 r

private lemma seriesMajorant_summable (j : ℕ) (μ ν : Fin 4) (r : ℕ) : Summable (seriesMajorant j μ ν r) := by
  apply summable_of_sum_le (f:=seriesMajorant j μ ν r)
    (fun a=>mul_nonneg (Real.exp_pos _).le (pairMajorant_nonneg _ _ _ _ _ _)) (c:=pairBudget r)
  intro S
  have hh:=sum_le_sum_of_subset_of_nonneg (f:=seriesMajorant j μ ν r) (Finset.subset_product (s:=S))
    (fun a _ _=>mul_nonneg (Real.exp_pos _).le (pairMajorant_nonneg j μ ν a.1 a.2 r))
  apply hh.trans
  rw [Finset.sum_product]
  simpa only [seriesMajorant,show (4:ℝ)*(factorDecayRate/1024)=factorDecayRate/256 by ring,pairBudget] using
    pairMajorant_weighted j μ ν (S.image Prod.fst) (S.image Prod.snd) r (η:=factorDecayRate/1024) le_rfl

private lemma pair_response_majorant (n j : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n))
    (r : ℕ) (a : Offset×Offset) (B : SU2WilsonAveragedRooted.Tangent n) (hB : B∈Metric.ball 0 radius) :
    ‖iteratedFDeriv ℝ r (pair n j U p a.1 a.2) B‖≤seriesMajorant j p.2.1.1 p.2.1.2 r a := by
  have hn : ‖B‖<radius := by simpa only [Metric.mem_ball,dist_zero_right] using hB
  have hs : ‖B‖≤factorDecayRate/256 := by
    dsimp only [radius,WilsonKineticWinding.rotationRadius] at hn
    linarith only [hn,factorDecayRate_pos]
  exact (pair_response n j U B p a.1 a.2 r).trans (by
    unfold seriesMajorant
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _) |>.trans_eq (by ring)))
      (pairMajorant_nonneg _ _ _ _ _ _))

lemma pair_series_smooth (n j : ℕ) (U : Field (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) :
    ContDiffOn ℝ ∞ (fun A : SU2WilsonAveragedRooted.Tangent n=>∑'a : Offset×Offset,pair n j U p a.1 a.2 A)
      (Metric.ball 0 radius) := by
  exact Mettapedia.Analysis.LocalSmoothSeries.contDiffOn_tsum
    (v:=seriesMajorant j p.2.1.1 p.2.1.2)
    (fun a=>(pair_smooth n j U p a.1 a.2).of_le (by simp))
    Metric.isOpen_ball (convex_ball 0 radius).isPreconnected
    (x₀:=0) (Metric.mem_ball_self radius_pos) (seriesMajorant_summable j p.2.1.1 p.2.1.2)
    (pair_response_majorant n j U p)

lemma pair_series_response_zero (n j : ℕ) (U : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) (r : ℕ) :
    iteratedFDeriv ℝ r (fun A : SU2WilsonAveragedRooted.Tangent n=>∑'a : Offset×Offset,pair n j U p a.1 a.2 A) 0=
      ∑'a : Offset×Offset,iteratedFDeriv ℝ r (pair n j U p a.1 a.2) 0 := by
  exact Mettapedia.Analysis.LocalSmoothSeries.iteratedFDeriv_tsum_on r
    (v:=seriesMajorant j p.2.1.1 p.2.1.2)
    (fun a=>(pair_smooth n j U p a.1 a.2).of_le (by simp))
    Metric.isOpen_ball (convex_ball 0 radius).isPreconnected
    (x₀:=0) (Metric.mem_ball_self radius_pos) (seriesMajorant_summable j p.2.1.1 p.2.1.2)
    (pair_response_majorant n j U p) (Metric.mem_ball_self radius_pos)

def selected (n : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) : ℝ :=
  ∑p∈T,potential (holonomy (fun i=>field n U A (linkAt p i)))

lemma selected_smooth (n : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) : ContDiff ℝ ω (selected n U T) := by
  apply ContDiff.sum
  intro p _
  exact (WilsonKineticResponse.contDiff_potential_rotation U p).comp (lift n).contDiff

def energy (n j : ℕ) (U : Field (doubleIndex n)) (T : Finset (Plaquette 4 (doubleIndex n)))
    (A : SU2WilsonAveragedRooted.Tangent n) : ℝ := integerEnergy j T (field n U A)

lemma energy_eq_series (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    energy n j U T=fun A=>wilsonReserve*selected n U T A+
      ∑p∈T,∑'a : Offset×Offset,pair n j U p a.1 a.2 A := by
  funext A
  unfold energy integerEnergy selected
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [pair_series_eq_rows]
  rfl

lemma energy_smooth (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) : ContDiffOn ℝ ∞ (energy n j U T) (Metric.ball 0 radius) := by
  rw [energy_eq_series]
  exact ((contDiff_const.mul (selected_smooth n U T)).of_le (by simp)).contDiffOn.add
    (ContDiffOn.sum (fun p _=>pair_series_smooth n j U p))

lemma energy_response_zero (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) :
    iteratedFDeriv ℝ r (energy n j U T) 0=
      wilsonReserve • iteratedFDeriv ℝ r (selected n U T) 0+
        ∑p∈T,∑'a : Offset×Offset,iteratedFDeriv ℝ r (pair n j U p a.1 a.2) 0 := by
  have h0 : (0 : SU2WilsonAveragedRooted.Tangent n)∈Metric.ball 0 radius:=Metric.mem_ball_self radius_pos
  have hs (p : Plaquette 4 (doubleIndex n)) : ContDiffAt ℝ r
      (fun A : SU2WilsonAveragedRooted.Tangent n=>∑'a : Offset×Offset,pair n j U p a.1 a.2 A) 0 :=
    (((pair_series_smooth n j U p).of_le (by simp)) 0 h0).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  rw [energy_eq_series,fun_iteratedFDeriv_add_apply
    ((contDiff_const.mul (selected_smooth n U T)).of_le (by simp)).contDiffAt (ContDiffAt.sum (fun p _=>hs p))]
  have he : (fun A : SU2WilsonAveragedRooted.Tangent n=>wilsonReserve*selected n U T A)=
      (fun A=>wilsonReserve • selected n U T A):=rfl
  rw [he,iteratedFDeriv_const_smul_apply' ((selected_smooth n U T).of_le (by simp)).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun p _=>hs p)]
  congr 1
  apply sum_congr rfl
  intro p _
  exact pair_series_response_zero n j U p r



lemma summable_pair_response_zero (n j : ℕ) (U : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) (r : ℕ) :
    Summable (fun a : Offset×Offset=>iteratedFDeriv ℝ r (pair n j U p a.1 a.2) 0) :=
  Summable.of_norm_bounded (summable_pairMajorant j p.2.1.1 p.2.1.2 r)
    (fun a=>pair_response_zero n j U p a.1 a.2 r)

lemma pair_hessian_sum_bound (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |∑p∈T,∑'a : Offset×Offset,iteratedFDeriv ℝ 2 (pair n j U p a.1 a.2) 0 ![A,A]|≤
      6*WilsonKineticResponse.pairResponseBudget 3*mass A := by
  have ht : Tendsto (fun K : Finset Offset=>∑p∈T,∑k∈K,∑h∈K,
      iteratedFDeriv ℝ 2 (pair n j U p k h) 0 ![A,A]) atTop
        (𝓝 (∑p∈T,∑'a : Offset×Offset,iteratedFDeriv ℝ 2 (pair n j U p a.1 a.2) 0 ![A,A])) := by
    apply tendsto_finsetSum
    intro p _
    have hs := (summable_pair_response_zero n j U p 2).hasSum
    have hh := ((continuous_eval_const ![A,A]).tendsto _).comp
      (hs.comp (Filter.tendsto_finsetProd_atTop.comp Filter.tendsto_atTop_diagonal))
    simpa only [Function.comp_def,_root_.sum_apply,
      Finset.sum_product,ContinuousMultilinearMap.tsum_eval (summable_pair_response_zero n j U p 2)] using hh
  apply le_of_tendsto ht.abs
  apply Filter.Eventually.of_forall
  intro K
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun h _=>pair_hessian_local n j U A p k h)))))).trans
  have hm:=selected_pair_mass n j K K T 2 (by norm_num) (η:=0)
    (by positivity [factorDecayRate_pos]) (fun i=>‖A i‖^2) (fun _=>sq_nonneg _)
  simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul,mass] using hm

private def fineProject (n : ℕ) (S : Finset (Link 4 (doubleIndex n))) :
    FineTangent n→L[ℝ]FineTangent n :=
  (Mettapedia.ProbabilityTheory.LogConcave.insertCoordinates S).comp
    (ContinuousLinearMap.pi (fun i : S=>ContinuousLinearMap.proj i.val))

private lemma fineProject_apply (n : ℕ) (S : Finset (Link 4 (doubleIndex n)))
    (A : FineTangent n) (e : Link 4 (doubleIndex n)) :
    fineProject n S A e=if e∈S then A e else 0 := by
  simp only [fineProject,ContinuousLinearMap.comp_apply,
    Mettapedia.ProbabilityTheory.LogConcave.insertCoordinates_apply,
    ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply]
  split_ifs <;> rfl

private lemma fineProject_square (n : ℕ) (S : Finset (Link 4 (doubleIndex n))) (A : FineTangent n) :
    ‖fineProject n S A‖^2≤∑e∈S,‖A e‖^2 := by
  have hsum : 0≤∑e∈S,‖A e‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have hn : ‖fineProject n S A‖≤Real.sqrt (∑e∈S,‖A e‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro e
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hsum,fineProject_apply]
    split_ifs with he
    · exact single_le_sum (fun i (_ : i∈S)=>sq_nonneg ‖A i‖) he
    · simpa only [norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using hsum
  have hh:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  rwa [Real.sq_sqrt hsum] at hh

private lemma fineProject_norm (n : ℕ) (S : Finset (Link 4 (doubleIndex n))) (A : FineTangent n) :
    ‖fineProject n S A‖≤∑e∈S,‖A e‖ := by
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun _ _=>norm_nonneg _))).mpr
  intro e
  rw [fineProject_apply]
  split_ifs with he
  · exact single_le_sum (fun i (_ : i∈S)=>norm_nonneg (A i)) he
  · simpa only [norm_zero] using sum_nonneg (fun i (_ : i∈S)=>norm_nonneg (A i))

lemma potential_hessian_local (n : ℕ) (U : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) (A : FineTangent n) :
    |iteratedFDeriv ℝ 2 (fun X : FineTangent n=>
      potential (holonomy (fun i=>WilsonKineticResponse.rotate U X (linkAt p i)))) 0 ![A,A]|≤
        32*(∑e∈support p,‖A e‖^2) := by
  let F:=fun X : FineTangent n=>potential (holonomy (fun i=>WilsonKineticResponse.rotate U X (linkAt p i)))
  let P:=fineProject n (support p)
  have he : F=F ∘ P := by
    funext X
    apply congrArg SU2WilsonBlockIntegration.potential
    apply congrArg holonomy
    funext i
    change expChart (X (linkAt p i))*U (linkAt p i)=expChart (P X (linkAt p i))*U (linkAt p i)
    simp only [P,fineProject_apply,show linkAt p i∈support p from mem_image.mpr ⟨i,mem_univ _,rfl⟩,ite_true]
  have hd:=P.iteratedFDeriv_comp_right (WilsonKineticResponse.contDiff_potential_rotation U p) 0 (i:=2) (by simp)
  rw [←he,P.map_zero] at hd
  change |iteratedFDeriv ℝ 2 F 0 ![A,A]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh:=(iteratedFDeriv ℝ 2 F 0).le_opNorm (fun i : Fin 2=>P (![A,A] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hp : ‖P A‖*‖P A‖≤∑e∈support p,‖A e‖^2 := by
    simpa only [←sq] using fineProject_square n (support p) A
  have hb : ‖iteratedFDeriv ℝ 2 F 0‖≤32 := by
    convert WilsonKineticResponse.potential_response U p 2 using 1
    norm_num only [F,pow_succ,pow_zero,mul_one,Nat.reduceMul]
  exact hh.trans (mul_le_mul hb hp (by positivity) (by norm_num))

lemma selected_hessian_bound (n : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |iteratedFDeriv ℝ 2 (selected n U T) 0 ![A,A]|≤192*mass A := by
  have he : selected n U T=(fun X : FineTangent n=>
    ∑p∈T,potential (holonomy (fun i=>WilsonKineticResponse.rotate U X (linkAt p i)))) ∘ lift n := rfl
  rw [he,(lift n).iteratedFDeriv_comp_right
    (ContDiff.sum (fun p _=>WilsonKineticResponse.contDiff_potential_rotation U p)) 0 (by simp),map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_fun_sum_apply (fun p _=>((WilsonKineticResponse.contDiff_potential_rotation U p).of_le (by simp)).contDiffAt)]
  have hv : (fun i : Fin 2=>lift n (![A,A] i))=![lift n A,lift n A] := by
    ext i;fin_cases i <;> rfl
  rw [hv]
  simp only [_root_.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun p _=>potential_hessian_local n U p (lift n A))).trans
  have hsupport (p : Plaquette 4 (doubleIndex n)) :
      (∑e∈support p,‖lift n A e‖^2)=∑i : Fin 4,‖lift n A (linkAt p i)‖^2 := by
    unfold support
    rw [sum_image (fun i _ k _ h=>linkAt_injective p h)]
  simp_rw [hsupport]
  apply (Finset.sum_le_univ_sum_of_nonneg (fun p=>by positivity)).trans_eq
  rw [←mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun e=>‖lift n A e‖^2)]
  change 32*(6*∑e : Link 4 (doubleIndex n),‖rootCoordinateL n e A‖^2)=_
  rw [WilsonConditionalSourceVariance.rootCoordinateL_mass]
  ring

/-- The complete source has a volume-independent second response at every group background. -/
lemma energy_hessian_bound (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |iteratedFDeriv ℝ 2 (energy n j U T) 0 ![A,A]|≤
      WilsonConditionalReference.referenceHessianBudget*mass A := by
  rw [energy_response_zero]
  simp only [_root_.add_apply,_root_.smul_apply,
    _root_.sum_apply,smul_eq_mul]
  simp_rw [ContinuousMultilinearMap.tsum_eval (summable_pair_response_zero n j U _ 2)]
  apply (abs_add_le _ _).trans
  have hw:=mul_le_mul_of_nonneg_left (selected_hessian_bound n U T A) wilsonReserve_pos.le
  have hw' : |wilsonReserve*iteratedFDeriv ℝ 2 (selected n U T) 0 ![A,A]|≤wilsonReserve*(192*mass A) := by
    simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using hw
  apply (add_le_add hw' (pair_hessian_sum_bound n j U T A)).trans
  unfold WilsonConditionalReference.referenceHessianBudget
  have hp : 0≤WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  have hm : 0≤mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith only [wilsonReserve_pos,hp,hm]



lemma integerChord_baseline_bound (n : ℕ) (U : Field (doubleIndex n)) {θ : ℝ}
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k : Offset) :
    ‖WilsonKineticCompletion.chord (integerBased (field n U 0) p k)‖≤θ := by
  rw [field_zero,integerBased,WilsonKineticCompletion.conjugate_chord,(SU2WilsonAveragedKernel.frame _ _).norm_map]
  exact hU _

def chordSize {n : ℕ} (U : Field n) (p : Plaquette 4 n) : ℝ :=
  ‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖

lemma integerChord_norm_zero (n : ℕ) (U : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) (k : Offset) :
    ‖WilsonKineticCompletion.chord (integerBased (field n U 0) p k)‖=
      chordSize U (p.1+residue (doubleIndex n) k,p.2) := by
  rw [field_zero,integerBased,WilsonKineticCompletion.conjugate_chord,
    (SU2WilsonAveragedKernel.frame _ _).norm_map]
  rfl

lemma pair_force_of_chords (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset)
    (hk : chordSize U (p.1+residue (doubleIndex n) k,p.2)≤θ)
    (hl : chordSize U (p.1+residue (doubleIndex n) l,p.2)≤θ) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => pair n j U p k l X) 0 C|≤
      3*θ*pairMajorant j p.2.1.1 p.2.1.2 k l 1*‖C‖ := by
  let f := fun X : Tangent n => WilsonKineticCompletion.chord (integerBased (field n U X) p k)
  let g := fun X : Tangent n => WilsonKineticCompletion.chord (integerBased (field n U X) p l)
  let a : ℝ := 2*(length k:ℝ)+4
  let b : ℝ := 2*(length l:ℝ)+4
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hf := (integerChord_smooth n U p k).differentiable (by simp)
  have hg := (integerChord_smooth n U p l).differentiable (by simp)
  have hf0 : ‖f 0‖≤θ := by
    simpa only [f,integerChord_norm_zero] using hk
  have hg0 : ‖g 0‖≤θ := by
    simpa only [g,integerChord_norm_zero] using hl
  have hdf : ‖fderiv ℝ f 0 C‖≤(6*a)*‖C‖ := by
    have hh := integerChord_response_zero n U p k 1
    simp only [norm_iteratedFDeriv_one,pow_one] at hh
    have hbnd : ‖fderiv ℝ f 0‖≤6*a := by
      dsimp only [f,a]
      nlinarith only [hh]
    exact ((fderiv ℝ f 0).le_opNorm C).trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  have hdg : ‖fderiv ℝ g 0 C‖≤(6*b)*‖C‖ := by
    have hh := integerChord_response_zero n U p l 1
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

lemma pair_force_of_chords_local (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset)
    (hk : chordSize U (p.1+residue (doubleIndex n) k,p.2)≤θ)
    (hl : chordSize U (p.1+residue (doubleIndex n) l,p.2)≤θ) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => pair n j U p k l X) 0 C|≤
      3*θ*pairMajorant j p.2.1.1 p.2.1.2 k l 1*(∑ i∈WilsonConditionalWinding.pairRootSupport n p k l,‖C i‖) := by
  let P := WilsonConditionalThird.projectSupport n (WilsonConditionalWinding.pairRootSupport n p k l)
  let F := fun X : Tangent n => pair n j U p k l X
  have he : F=F ∘ P := by
    funext X
    apply pair_depends n j U p k l
    intro i hi
    change X i=WilsonConditionalThird.projectSupport n (WilsonConditionalWinding.pairRootSupport n p k l) X i
    simp only [WilsonConditionalThird.projectSupport_apply,hi,ite_true]
  have hd : fderiv ℝ F 0 C=fderiv ℝ F 0 (P C) := by
    have hh := P.iteratedFDeriv_comp_right (pair_smooth n j U p k l) 0 (i := 1) (by simp)
    rw [←he] at hh
    have h := congrArg (fun L : (Tangent n) [×1]→L[ℝ] ℝ => L ![C]) hh
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_one_apply,
      Matrix.cons_val_zero,P.map_zero] using h
  change |fderiv ℝ F 0 C|≤_
  rw [hd]
  exact (pair_force_of_chords n j U hθ p k l hk hl (P C)).trans
    (mul_le_mul_of_nonneg_left (WilsonConditionalThird.projectSupport_norm n (WilsonConditionalWinding.pairRootSupport n p k l) C)
      (by positivity [pairMajorant_nonneg j p.2.1.1 p.2.1.2 k l 1]))

lemma pair_force_bound (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i => U (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => pair n j U p k l X) 0 C|≤
      3*θ*pairMajorant j p.2.1.1 p.2.1.2 k l 1*‖C‖ := by
  exact pair_force_of_chords n j U hθ p k l (hV _) (hV _) C

lemma pair_force_local (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i => U (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => pair n j U p k l X) 0 C|≤
      3*θ*pairMajorant j p.2.1.1 p.2.1.2 k l 1*(∑ i∈WilsonConditionalWinding.pairRootSupport n p k l,‖C i‖) := by
  exact pair_force_of_chords_local n j U hθ p k l (hV _) (hV _) C




lemma selected_force_supported (n : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (A : SU2WilsonAveragedRooted.Tangent n) (hA : ∀i∉S,A i=0)
    (hU : ∀p : Plaquette 4 (doubleIndex n),
      (∃i∈S,∃e∈support p,i∈rootSupport n e)→chordSize U p≤θ) :
    |fderiv ℝ (selected n U T) 0 A|≤18*θ*(∑i,‖A i‖) := by
  let c : ℝ→Field (doubleIndex n):=fun t=>field n U (t • A)
  let a : Link 4 (doubleIndex n)→ℝ:=fun e=>3*‖rootCoordinateL n e A‖
  have hjet (e : Link 4 (doubleIndex n)) :
      SU2WilsonAveragedSmallFieldHessian.RelativeUnitCurveJet
        (fun t=>quaternion (c t e)) (fun t=>quaternion (c t e)) 0 (a e) 0 := by
    have h:= (SU2WilsonAveragedSmallFieldHessian.unitCurveJet_logRay
      (by simp : ‖(0:Vector)‖≤1) (rootCoordinateL n e A)).mul
        (SU2WilsonAveragedNormalizerHessian.UnitCurveJet.const (U e) 0)
    have h' : SU2WilsonAveragedNormalizerHessian.UnitCurveJet (fun t=>quaternion (c t e)) 0 (a e) := by
      simpa only [c,a,field,WilsonKineticResponse.rotate,ContinuousLinearMap.map_smul,
        ContinuousLinearMap.pi_apply,lift,Pi.smul_apply,zero_add,quaternion_mul,add_zero] using h
    exact ⟨h',h',le_rfl,by simp,by simp,by simp⟩
  have hb (p : Plaquette 4 (doubleIndex n)) :
      |fderiv ℝ (fun X : SU2WilsonAveragedRooted.Tangent n=>potential (holonomy (fun i=>field n U X (linkAt p i)))) 0 A|≤
        θ*(∑i : Fin 4,a (linkAt p i)) := by
    have hF : DifferentiableAt ℝ (fun X : SU2WilsonAveragedRooted.Tangent n=>
      potential (holonomy (fun i=>field n U X (linkAt p i)))) 0 :=
      (((WilsonKineticResponse.contDiff_potential_rotation U p).comp (lift n).contDiff).differentiable (by simp)).differentiableAt
    have hr : HasDerivAt (fun t : ℝ=>t • A) A 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const A
    have hF' : HasFDerivAt (fun X : SU2WilsonAveragedRooted.Tangent n=>
      potential (holonomy (fun i=>field n U X (linkAt p i))))
        (fderiv ℝ (fun X : SU2WilsonAveragedRooted.Tangent n=>
          potential (holonomy (fun i=>field n U X (linkAt p i)))) 0) ((fun t : ℝ=>t • A) 0) := by
      simpa only [zero_smul] using hF.hasFDerivAt
    have hd:=hF'.comp_hasDerivAt (0:ℝ) hr
    change HasDerivAt (fun t=>potential (holonomy (fun i=>c t (linkAt p i)))) _ 0 at hd
    by_cases hp : ∃i∈S,∃e∈support p,i∈rootSupport n e
    · have hj:=SU2WilsonAveragedSmallFieldHessian.relativeUnitCurveJet_holonomy c c a hjet p
      have hh:=WilsonConditionalCenter.potential_first_bound hj.left
        (by simpa only [c,zero_smul,field_zero,chordSize] using hU p hp)
      rw [hd.deriv] at hh
      exact hh
    · have he (t : ℝ) (e : Link 4 (doubleIndex n)) (he : e∈support p) : c t e=U e := by
        dsimp only [c]
        calc
          _=field n U 0 e := by
            apply field_depends
            intro i hi
            have hn : i∉S := fun hS=>hp ⟨i,hS,e,he,hi⟩
            simp only [Pi.smul_apply,hA i hn,smul_zero,Pi.zero_apply]
          _=U e := congrFun (field_zero n U) e
      have heq : (fun t : ℝ=>potential (holonomy (fun i=>c t (linkAt p i))))=
          (fun _ : ℝ=>potential (holonomy (fun i=>U (linkAt p i)))) := by
        funext t
        refine congrArg (fun x => potential (holonomy x)) ?_
        funext i
        exact he t _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      have hh:=hd.deriv
      rw [heq,deriv_const] at hh
      rw [←hh,abs_zero]
      positivity
  unfold selected
  have hc (p : Plaquette 4 (doubleIndex n)) : DifferentiableAt ℝ
      (fun X : SU2WilsonAveragedRooted.Tangent n=>potential (holonomy (fun i=>field n U X (linkAt p i)))) 0 :=
    (((WilsonKineticResponse.contDiff_potential_rotation U p).comp (lift n).contDiff).differentiable (by simp)).differentiableAt
  rw [fderiv_fun_sum (fun p _=>hc p)]
  simp only [_root_.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun p _=>hb p)).trans
  apply (Finset.sum_le_univ_sum_of_nonneg (fun p=>by dsimp only [a];positivity)).trans_eq
  rw [←mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total a]
  dsimp only [a]
  rw [←mul_sum]
  change θ*(6*(3*(∑e : Link 4 (doubleIndex n),‖rootVectorL n A e‖)))=_
  rw [WilsonCurrentForces.rootVectorL_l1]
  ring

lemma selected_force_bound (n : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |fderiv ℝ (selected n U T) 0 A|≤18*θ*(∑i,‖A i‖) := by
  exact selected_force_supported n U hθ T univ A
    (fun i hi=>False.elim (hi (Finset.mem_univ i))) (fun p _=>hU p)

/-- Physical regularity of the base field controls the complete source force. -/
lemma energy_force_bound (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |fderiv ℝ (energy n j U T) 0 A|≤WilsonConditionalReference.referenceForceBudget*θ*(∑i,‖A i‖) := by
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
      (18*WilsonKineticResponse.pairResponseBudget 2)*θ*(∑i,‖A i‖) := by
    apply le_of_tendsto ht.abs (Filter.Eventually.of_forall (fun K=>?_))
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pair_force_local n j U hθ hU p k h A)))))).trans
    have hm:=selected_pair_mass n j K K T 1 (by norm_num) (η:=0)
      (by positivity [factorDecayRate_pos]) (fun i=>‖A i‖) (fun _=>norm_nonneg _)
    simp only [mul_zero,zero_mul,Real.exp_zero,one_mul] at hm
    have hh:=mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ)≤3) hθ)
    convert! hh using 1
    · simp only [mul_sum,mul_assoc]
    · ring
  have hd:=congrArg (fun L : (SU2WilsonAveragedRooted.Tangent n) [×1]→L[ℝ] ℝ=>L ![A])
    (energy_response_zero n j U T 1)
  simp only [_root_.add_apply,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    ContinuousMultilinearMap.tsum_eval (summable_pair_response_zero n j U _ 1),
    iteratedFDeriv_one_apply,Matrix.cons_val_zero] at hd
  rw [hd]
  have hw : |wilsonReserve*fderiv ℝ (selected n U T) 0 A|≤wilsonReserve*(18*θ*(∑i,‖A i‖)) := by
    simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using
      mul_le_mul_of_nonneg_left (selected_force_bound n U hθ hU T A) wilsonReserve_pos.le
  exact ((abs_add_le _ _).trans (add_le_add hw hp)).trans_eq (by
    unfold WilsonConditionalReference.referenceForceBudget
    ring)



def cutoff (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) : ℝ :=
  wilsonReserve*selected n U T A+∑p∈T,∑k∈K,∑h∈K,pair n j U p k h A

private lemma cutoff_smooth (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) : ContDiff ℝ ω (cutoff n j K U T) :=
  (contDiff_const.mul (selected_smooth n U T)).add
    (ContDiff.sum (fun p _=>ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pair_smooth n j U p k h))))

private lemma cutoff_response (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) :
    iteratedFDeriv ℝ r (cutoff n j K U T) 0=
      wilsonReserve • iteratedFDeriv ℝ r (selected n U T) 0+
        ∑p∈T,∑k∈K,∑h∈K,iteratedFDeriv ℝ r (pair n j U p k h) 0 := by
  unfold cutoff
  rw [fun_iteratedFDeriv_add_apply
    ((contDiff_const.mul (selected_smooth n U T)).of_le (by simp)).contDiffAt
    ((ContDiff.sum (fun p _=>ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pair_smooth n j U p k h)))).of_le (by simp)).contDiffAt]
  rw [show (fun X : SU2WilsonAveragedRooted.Tangent n=>wilsonReserve*selected n U T X)=
    (fun X=>wilsonReserve • selected n U T X) from rfl,
    iteratedFDeriv_const_smul_apply' ((selected_smooth n U T).of_le (by simp)).contDiffAt]
  congr 1
  rw [iteratedFDeriv_fun_sum_apply (fun p _=>
    ((ContDiff.sum (fun k _=>ContDiff.sum (fun h _=>pair_smooth n j U p k h))).of_le (by simp)).contDiffAt)]
  apply sum_congr rfl
  intro p _
  rw [iteratedFDeriv_fun_sum_apply (fun k _=>
    ((ContDiff.sum (fun h _=>pair_smooth n j U p k h)).of_le (by simp)).contDiffAt)]
  apply sum_congr rfl
  intro k _
  exact iteratedFDeriv_fun_sum_apply (fun h _=>(pair_smooth n j U p k h).of_le (by simp) |>.contDiffAt)

private lemma cutoff_hessian_bound (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |iteratedFDeriv ℝ 2 (cutoff n j K U T) 0 ![A,A]|≤
      WilsonConditionalReference.referenceHessianBudget*mass A := by
  rw [cutoff_response]
  simp only [_root_.add_apply,_root_.smul_apply,_root_.sum_apply,smul_eq_mul]
  have hp : |∑p∈T,∑k∈K,∑h∈K,iteratedFDeriv ℝ 2 (pair n j U p k h) 0 ![A,A]|≤
      6*WilsonKineticResponse.pairResponseBudget 3*mass A := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pair_hessian_local n j U A p k h)))))).trans
    simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul,mass] using
      selected_pair_mass n j K K T 2 (by norm_num) (η:=0)
        (by positivity [factorDecayRate_pos]) (fun i=>‖A i‖^2) (fun _=>sq_nonneg _)
  have hw : |wilsonReserve*iteratedFDeriv ℝ 2 (selected n U T) 0 ![A,A]|≤wilsonReserve*(192*mass A) := by
    simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using
      mul_le_mul_of_nonneg_left (selected_hessian_bound n U T A) wilsonReserve_pos.le
  apply ((abs_add_le _ _).trans (add_le_add hw hp)).trans
  have hP : 0≤WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  have hm : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  unfold WilsonConditionalReference.referenceHessianBudget
  nlinarith only [wilsonReserve_pos,hP,hm]

private lemma cutoff_force_bound (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |fderiv ℝ (cutoff n j K U T) 0 A|≤WilsonConditionalReference.referenceForceBudget*θ*(∑i,‖A i‖) := by
  have hd:=congrArg (fun L : (SU2WilsonAveragedRooted.Tangent n) [×1]→L[ℝ] ℝ=>L ![A])
    (cutoff_response n j K U T 1)
  simp only [_root_.add_apply,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    iteratedFDeriv_one_apply,Matrix.cons_val_zero] at hd
  rw [hd]
  have hp : |∑p∈T,∑k∈K,∑h∈K,fderiv ℝ (pair n j U p k h) 0 A|≤
      (18*WilsonKineticResponse.pairResponseBudget 2)*θ*(∑i,‖A i‖) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun k _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h _=>pair_force_local n j U hθ hU p k h A)))))).trans
    have hm:=selected_pair_mass n j K K T 1 (by norm_num) (η:=0)
      (by positivity [factorDecayRate_pos]) (fun i=>‖A i‖) (fun _=>norm_nonneg _)
    simp only [mul_zero,zero_mul,Real.exp_zero,one_mul] at hm
    have hh:=mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ)≤3) hθ)
    convert! hh using 1
    · simp only [mul_sum,mul_assoc]
    · ring
  have hw : |wilsonReserve*fderiv ℝ (selected n U T) 0 A|≤wilsonReserve*(18*θ*(∑i,‖A i‖)) := by
    simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using
      mul_le_mul_of_nonneg_left (selected_force_bound n U hθ hU T A) wilsonReserve_pos.le
  exact ((abs_add_le _ _).trans (add_le_add hw hp)).trans_eq (by
    unfold WilsonConditionalReference.referenceForceBudget
    ring)

private lemma cutoff_shift (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) (s t : ℝ) :
    cutoff n j K U T ((s+t) • A)=cutoff n j K (field n U (t • A)) T (s • A) := by
  simp only [cutoff,selected,pair,field_smul_add]

private lemma cutoff_hessian_ray (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) (t : ℝ) :
    |iteratedFDeriv ℝ 2 (cutoff n j K U T) (t • A) (fun _ : Fin 2=>A)|≤
      WilsonConditionalReference.referenceHessianBudget*mass A := by
  let F:=cutoff n j K U T
  let G:=cutoff n j K (field n U (t • A)) T
  have hF:=Mettapedia.Analysis.DirectionalTaylor.iteratedDeriv_line_eq F (cutoff_smooth n j K U T) 0 A t 2
  have hG:=Mettapedia.Analysis.DirectionalTaylor.iteratedDeriv_line_eq G
    (cutoff_smooth n j K (field n U (t • A)) T) 0 A 0 2
  simp only [zero_add,zero_smul] at hF hG
  have he : (fun s : ℝ=>G (s • A))=(fun s : ℝ=>F ((s+t) • A)) := by
    funext s
    exact (cutoff_shift n j K U T A s t).symm
  have heval : (fun _ : Fin 2=>A)=![A,A] := by ext i;fin_cases i <;> rfl
  rw [←hF]
  have hshift : iteratedDeriv 2 (fun s : ℝ=>F ((s+t) • A)) 0=
      iteratedDeriv 2 (fun s : ℝ=>F (s • A)) t := by
    have hh:=congrFun (iteratedDeriv_comp_add_const (f:=fun s : ℝ=>F (s • A)) (n:=2) (s:=t)) 0
    simpa only [zero_add] using hh
  rw [←hshift,←he,hG,heval]
  exact cutoff_hessian_bound n j K (field n U (t • A)) T A

/-- First response of the finite complete-source approximation. -/
lemma cutoff_fderiv (n j : ℕ) (K : Finset Offset) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    fderiv ℝ (cutoff n j K U T) 0 A=
      wilsonReserve*fderiv ℝ (selected n U T) 0 A+
        ∑p∈T,∑k∈K,∑h∈K,fderiv ℝ (pair n j U p k h) 0 A := by
  have hd:=congrArg (fun L : (Tangent n) [×1]→L[ℝ] ℝ=>L ![A]) (cutoff_response n j K U T 1)
  simpa only [_root_.add_apply,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    iteratedFDeriv_one_apply,Matrix.cons_val_zero] using hd

lemma energy_increment_of_cutoff_force (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n)
    (B : ℝ) (hB : ∀K : Finset Offset,|fderiv ℝ (cutoff n j K U T) 0 A|≤B) :
    |integerEnergy j T (field n U A)-integerEnergy j T U|≤
      B+
        (WilsonConditionalReference.referenceHessianBudget/2)*mass A := by
  have ht (B : SU2WilsonAveragedRooted.Tangent n) :
      Tendsto (fun K : Finset Offset=>cutoff n j K U T B) atTop (𝓝 (energy n j U T B)) := by
    rw [energy_eq_series]
    apply tendsto_const_nhds.add
    apply tendsto_finsetSum
    intro p _
    have hs : Summable (fun a : Offset×Offset=>pair n j U p a.1 a.2 B) := by
      simp_rw [pair_eq_truncation]
      exact (WilsonReferenceTruncation.summable_pair j (field n U B) p false).add
        (WilsonReferenceTruncation.summable_pair j (field n U B) p true)
    have hh:=hs.hasSum.comp (Filter.tendsto_finsetProd_atTop.comp Filter.tendsto_atTop_diagonal)
    simpa only [Function.comp_def,Finset.sum_product] using hh
  have hlim := ((ht A).sub (ht 0)).abs
  have he : energy n j U T A-energy n j U T 0=integerEnergy j T (field n U A)-integerEnergy j T U := by
    simp only [WilsonWindingHaarIncrement.energy,field_zero]
  rw [he] at hlim
  apply le_of_tendsto hlim (Filter.Eventually.of_forall (fun K=>?_))
  have hTaylor:=Mettapedia.Analysis.DirectionalTaylor.quadratic_taylor_remainder_le
    (cutoff n j K U T) (cutoff_smooth n j K U T) A
    (fun t _=>cutoff_hessian_ray n j K U T A t)
  have hforce:=hB K
  have htriangle : |cutoff n j K U T A-cutoff n j K U T 0|≤
      |cutoff n j K U T A-cutoff n j K U T 0-fderiv ℝ (cutoff n j K U T) 0 A|+
        |fderiv ℝ (cutoff n j K U T) 0 A| := by
    simpa only [sub_add_cancel] using abs_add_le
      (cutoff n j K U T A-cutoff n j K U T 0-fderiv ℝ (cutoff n j K U T) 0 A)
      (fderiv ℝ (cutoff n j K U T) 0 A)
  linarith only [htriangle,hTaylor,hforce]

lemma energy_increment (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : SU2WilsonAveragedRooted.Tangent n) :
    |integerEnergy j T (field n U A)-integerEnergy j T U|≤
      WilsonConditionalReference.referenceForceBudget*θ*(∑i,‖A i‖)+
        (WilsonConditionalReference.referenceHessianBudget/2)*mass A := by
  exact energy_increment_of_cutoff_force n j U T A _
    (fun K=>cutoff_force_bound n j K U hθ hU T A)



lemma energy_increment_supported (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (A : SU2WilsonAveragedRooted.Tangent n) (hA : ∀i∉S,A i=0) :
    |integerEnergy j T (field n U A)-integerEnergy j T U|≤
      WilsonConditionalReference.referenceHessianBudget*(mass A+(θ^2/2)*(S.card:ℝ)) := by
  have hsum : (∑i,‖A i‖)=∑i∈S,‖A i‖ := by
    apply (sum_subset (subset_univ S) (fun i _ hi=>by simp only [hA i hi,norm_zero])).symm
  have hmass : mass A=∑i∈S,‖A i‖^2 := by
    apply (sum_subset (subset_univ S) (fun i _ hi=>by simp only [hA i hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0)])).symm
  have hY : θ*(∑i,‖A i‖)≤(mass A+θ^2*(S.card:ℝ))/2 := by
    rw [hsum,hmass,mul_sum]
    calc
      _≤∑i∈S,(‖A i‖^2+θ^2)/2 := sum_le_sum (fun i _=>by nlinarith only [sq_nonneg (‖A i‖-θ)])
      _=_ := by rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul];ring
  have hf:=mul_le_mul_of_nonneg_right WilsonConditionalReference.referenceForceBudget_le
    (mul_nonneg hθ (sum_nonneg (fun i (_ : i∈(univ : Finset (RootIndex n)))=>norm_nonneg (A i))))
  have hF : WilsonConditionalReference.referenceForceBudget*θ*(∑i,‖A i‖)≤
      WilsonConditionalReference.referenceHessianBudget*((mass A+θ^2*(S.card:ℝ))/2) := by
    have hf' : WilsonConditionalReference.referenceForceBudget*θ*(∑i,‖A i‖)≤
        WilsonConditionalReference.referenceHessianBudget*(θ*(∑i,‖A i‖)) := by
      simpa only [mul_assoc] using hf
    exact hf'.trans (mul_le_mul_of_nonneg_left hY WilsonConditionalReference.referenceHessianBudget_pos.le)
  have he:=energy_increment n j U hθ hU T A
  nlinarith only [he,hF]

/-- The unchanged source rate pays arbitrary supported rotations of norm at most pi. -/
lemma frozen_source_increment_supported (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (A : SU2WilsonAveragedRooted.Tangent n) (hA : ∀i∉S,A i=0) (hπ : ∀i∈S,‖A i‖≤Real.pi) :
    WilsonKineticResponse.sourceRate*|integerEnergy j T (field n U A)-integerEnergy j T U|≤
      (1/524352:ℝ)*(∑i∈S,potential (expChart (A i)))+
        (WilsonConditionalCenter.centerGap/8)*θ^2*(S.card:ℝ) := by
  have hmass : mass A≤(Real.pi^2/2)*(∑i∈S,potential (expChart (A i))) := by
    have he : mass A=∑i∈S,‖A i‖^2 := by
      apply (sum_subset (subset_univ S) (fun i _ hi=>by simp only [hA i hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0)])).symm
    rw [he,mul_sum]
    apply sum_le_sum
    intro i hi
    have hh:=mul_le_mul_of_nonneg_left (SU2HaarLaplace.potential_expChart_lower (hπ i hi))
      (div_nonneg (sq_nonneg Real.pi) (by norm_num : (0:ℝ)≤2))
    apply le_trans _ hh
    have hp : Real.pi≠0:=Real.pi_pos.ne'
    field_simp
    rfl
  have hm0 : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hB:=mul_le_mul_of_nonneg_right WilsonConditionalReference.frozen_rate_hessian_budget
    (show 0≤mass A+(θ^2/2)*(S.card:ℝ) by positivity [hm0])
  have hI:=mul_le_mul_of_nonneg_left (energy_increment_supported n j U hθ hU T S A hA)
    WilsonKineticResponse.sourceRate_pos.le
  have hmid : WilsonKineticResponse.sourceRate*|integerEnergy j T (field n U A)-integerEnergy j T U|≤
      (WilsonConditionalCenter.centerGap/4)*(mass A+(θ^2/2)*(S.card:ℝ)) := by
    exact hI.trans (by simpa only [mul_assoc] using hB)
  have hgpi : WilsonConditionalCenter.centerGap*Real.pi^2=(1/65544:ℝ) := by
    unfold WilsonConditionalCenter.centerGap WilsonConditionalKinetic.kineticRate
    have hp : Real.pi≠0:=Real.pi_pos.ne'
    field_simp
    norm_num
  have hh:=mul_le_mul_of_nonneg_left hmass (div_nonneg WilsonConditionalCenter.centerGap_pos.le (by norm_num : (0:ℝ)≤4))
  have hc : (WilsonConditionalCenter.centerGap/4)*(Real.pi^2/2)=(1/524352:ℝ) := by
    calc
      _=WilsonConditionalCenter.centerGap*Real.pi^2/8 := by ring
      _=_ := by rw [hgpi];norm_num
  rw [←mul_assoc,hc] at hh
  nlinarith only [hmid,hh]



private def antipodeLog : Vector := WithLp.toLp 2 ![Real.pi,0,0]

private lemma antipodeLog_norm : ‖antipodeLog‖=Real.pi := by
  apply (sq_eq_sq₀ (norm_nonneg _) Real.pi_pos.le).mp
  simp [antipodeLog,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

private def principal (u : SU2) : Vector :=
  if -1<Thermal.scalar u then logChart u else antipodeLog

private lemma principal_exp (u : SU2) : expChart (principal u)=u := by
  unfold principal
  split_ifs with hu
  · exact expChart_logChart u hu
  · have hh : u∈{v : SU2 | ¬ -1<Thermal.scalar v}:=hu
    rw [scalar_compl_chart_singleton] at hh
    exact (Set.mem_singleton_iff.mp hh).symm

private lemma principal_norm (u : SU2) : ‖principal u‖≤Real.pi := by
  unfold principal
  split_ifs
  · exact (norm_logChart_lt_pi u).le
  · exact antipodeLog_norm.le

private lemma principal_one : principal 1=0 := by
  simp [principal,SU2WilsonCoordinates.scalar_one]

/-- Every supported root configuration has a supported logarithm, including antipodal coordinates. -/
lemma exists_root_log (n : ℕ) (S : Finset (RootIndex n)) (u : RootConfig n)
    (hu : ∀i∉S,u i=1) :
    ∃A : SU2WilsonAveragedRooted.Tangent n,
      (∀i∉S,A i=0) ∧ (∀i,‖A i‖≤Real.pi) ∧ (∀i,expChart (A i)=u i) := by
  exact ⟨fun i=>principal (u i),(fun i hi=>by dsimp only;rw [hu i hi,principal_one]),
    (fun i=>principal_norm (u i)),fun i=>principal_exp (u i)⟩

/-- The complete integer-path source is controlled on every root group configuration. -/
lemma frozen_root_source_increment (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (u : RootConfig n) (hu : ∀i∉S,u i=1) :
    WilsonKineticResponse.sourceRate*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)|≤
      (1/524352:ℝ)*(∑i∈S,potential (u i))+
        (WilsonConditionalCenter.centerGap/8)*θ^2*(S.card:ℝ) := by
  obtain ⟨A,hA,hπ,he⟩:=exists_root_log n S u hu
  have hreg : ∀p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i=>referenceLift V (linkAt p i)))-1‖≤θ :=
    WilsonConditionalKinetic.fine_reference_chord V hθ hV
  have hh:=frozen_source_increment_supported n j (referenceLift V) hθ hreg T S A hA (fun i _=>hπ i)
  have hfield : field n (referenceLift V) A=rootedSection n V u := by
    have href : rootedSection n V 1=referenceLift V := rootedSection_one n V
    rw [←href,field_eq_rootedSection]
    congr 1
    funext i
    simp only [rotateRoot,he,Pi.one_apply,mul_one]
  simpa only [hfield,he] using hh



/-- The actual primitive Wilson cost controls all independent root potentials. -/
lemma wilson_cost_lower (n : ℕ) {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (V : Field n) (u : RootConfig n) :
    (β/65544)*SU2HaarLaplace.coordinatePotential u≤
      WilsonRegionalNormalization.cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u := by
  let U:=rootedSection n V u
  have hP:=SU2WilsonAveragedClassical.softPenalty_nonneg V U
  have hk:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    SU2WilsonAveragedClassical.relativeKernelCost_ge (show 0≤s by linarith) (norm_mean_le U l) (V l))
  simp only [←mul_sum] at hk
  change s*SU2WilsonAveragedClassical.softPenalty V U≤_ at hk
  have hd:=SU2WilsonAveragedEntropy.rootedDistance_le_action (by norm_num : (0:ℝ)<4) V U
  norm_num only [show (32:ℝ)/4=8 by norm_num,show (65536:ℝ)+8=65544 by norm_num] at hd
  rw [rootedDistance_rootedSection] at hd
  have hd':=mul_le_mul_of_nonneg_left hd hβ
  have hm:=mul_le_mul_of_nonneg_right hs hP
  change _≤β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+_
  unfold SU2WilsonAveragedClassical.classicalAction at hd'
  dsimp only [SU2HaarLaplace.coordinatePotential]
  nlinarith only [hd',hk,hm]

/-- The source debit leaves seven eighths of the exact primitive conditional cost. -/
lemma sourced_wilson_cost_lower (n j : ℕ) {β s θ : ℝ} (hβ : 0≤β) (hs : 4*β≤s) (hθ : 0≤θ)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (u : RootConfig n) (hu : ∀i∉S,u i=1) :
    (7/8:ℝ)*WilsonRegionalNormalization.cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u-
        β*(WilsonConditionalCenter.centerGap/8)*θ^2*(S.card:ℝ)≤
      WilsonRegionalNormalization.cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u-
        WilsonKineticResponse.sourceRate*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)) := by
  have hD : (∑i∈S,potential (u i))=SU2HaarLaplace.coordinatePotential u := by
    apply sum_subset (subset_univ S)
    intro i _ hi
    simp only [hu i hi,SU2WilsonAssembly.Periodic.potential_one]
  have hI:=mul_le_mul_of_nonneg_left (frozen_root_source_increment n j V hθ hV T S u hu) hβ
  rw [hD] at hI
  have hC:=wilson_cost_lower n hβ hs V u
  have hσβ : 0≤WilsonKineticResponse.sourceRate*β:=mul_nonneg WilsonKineticResponse.sourceRate_pos.le hβ
  have ha:=mul_le_mul_of_nonneg_left
    (le_abs_self (integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V))) hσβ
  nlinarith only [hI,hC,ha]



/-- The original regional denominator and the tempered-cost numerator are
both retained; no local normalizer comparison is assumed. -/
lemma regional_source_ratio_le (n j : ℕ) {β s θ : ℝ} (hβ : 0≤β) (hs : 4*β≤s) (hθ : 0≤θ)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n)) :
    (∫u : S→SU2,Real.exp (WilsonKineticResponse.sourceRate*β*
        (integerEnergy j T (rootedSection n V (WilsonRegionalNormalization.patch S u))-
          integerEnergy j T (referenceLift V)))*
        WilsonRegionalNormalization.regionWeight β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S u)/
      WilsonRegionalNormalization.regionPartition β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S≤
    Real.exp (β*(WilsonConditionalCenter.centerGap/8)*θ^2*(S.card:ℝ))*
        (∫u : S→SU2,Real.exp (-(7/8:ℝ)*WilsonRegionalNormalization.cost β s
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V (WilsonRegionalNormalization.patch S u)))/
      WilsonRegionalNormalization.regionPartition β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S := by
  have ci {f : (S→SU2)→ℝ} (hf : Continuous f) : Integrable f (volume : Measure (S→SU2)) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume hf
  have hi := integral_mono
    (ci (by fun_prop) : Integrable (fun u : S→SU2=>Real.exp (WilsonKineticResponse.sourceRate*β*
        (integerEnergy j T (rootedSection n V (WilsonRegionalNormalization.patch S u))-
          integerEnergy j T (referenceLift V)))*
        WilsonRegionalNormalization.regionWeight β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S u) volume)
    (ci (by fun_prop) : Integrable (fun u : S→SU2=>
      Real.exp (β*(WilsonConditionalCenter.centerGap/8)*θ^2*(S.card:ℝ))*
        Real.exp (-(7/8:ℝ)*WilsonRegionalNormalization.cost β s
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V (WilsonRegionalNormalization.patch S u))) volume)
    (fun u=>by
      have hu : ∀i∉S,WilsonRegionalNormalization.patch S u i=1 := by
        intro i hi
        simp only [WilsonRegionalNormalization.patch,Function.updateFinset,dite_eq_right hi,Pi.one_apply]
      have hh:=sourced_wilson_cost_lower n j hβ hs hθ V hV T S _ hu
      change Real.exp _*Real.exp _≤Real.exp _*Real.exp _
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hh])
  rw [integral_const_mul] at hi
  exact div_le_div_of_nonneg_right hi (WilsonRegionalNormalization.regionPartition_pos β s
    (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S).le



/-- At thermal regularity the background debit is independent of the coupling. -/
lemma thermal_sourced_wilson_cost_lower (n j : ℕ) {β s p : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hp : 0≤p)
    (V : Field n) (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (u : RootConfig n) (hu : ∀i∉S,u i=1) :
    (7/8:ℝ)*WilsonRegionalNormalization.cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u-
        (WilsonConditionalCenter.centerGap/8)*p^2*(S.card:ℝ)≤
      WilsonRegionalNormalization.cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u-
        WilsonKineticResponse.sourceRate*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)) := by
  have hh:=sourced_wilson_cost_lower n j hβ.le hs (div_nonneg hp (Real.sqrt_nonneg β)) V hV T S u hu
  have he : β*(WilsonConditionalCenter.centerGap/8)*(p/Real.sqrt β)^2*(S.card:ℝ)=
      (WilsonConditionalCenter.centerGap/8)*p^2*(S.card:ℝ) := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  rwa [he] at hh

end Mettapedia.QuantumTheory.YangMills.WilsonWindingHaarIncrement
