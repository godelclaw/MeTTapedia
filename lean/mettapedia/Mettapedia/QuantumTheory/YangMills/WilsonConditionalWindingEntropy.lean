/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingSource
import Mettapedia.ProbabilityTheory.WeightedMeanResponse
import Mettapedia.Analysis.ParametricMinimum

/-!
# Centered entropy of the complete Wilson winding source

All integer connector paths remain in the positive inserted reference.
Finite cutoffs are differentiated and estimated under the same actual
fully sourced primitive chart law. Fatou's lemma passes common L1 bounds
to the complete Taylor remainders without changing that law or its center.

The signed mean displacement is O(1/beta); every selected reference has a
beta-scaled mean bias proportional to its test-anchor count. Integration
in the fixed source interval bounds the log partition change after the
exact classical minimum shift is subtracted. Constants precede volume,
reference index, retained fields and independent source/test anchors.

Both frozen rates are unchanged. The prior remains the primitive rooted
Wilson conditional Hamiltonian, including its soft-kernel and Haar chart
potentials. This theorem does not reconstruct the chart complement,
identify the minimum shift with a retained interaction, or prove an
inductive generated-law or full-Haar signed-reserve estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingEntropy
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonJets
open SU2WilsonAveragedRegional SU2WilsonAveragedSmallFieldVariance
open WilsonKineticReference WilsonKineticWinding
open WilsonKineticResponse (responseOrder)
open WilsonConditionalKinetic WilsonConditionalCenter
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave
open Mettapedia.Analysis.ExponentialLattice
open WilsonConditionalWinding WilsonConditionalReference WilsonConditionalWindingSource
open SU2WilsonAveragedResolvent SU2WilsonAveragedHaarFrames
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

private lemma pairTerm_third_local (n j : ℕ) (V : Field n) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) (k l : Offset) :
    |iteratedFDeriv ℝ 3 (fun X : Tangent n =>
      pairTerm n j V p k l X) B ![A,A,C]|≤
        27*pairMajorant j p.2.1.1 p.2.1.2 k l 3*
          (∑ i∈WilsonConditionalWinding.pairRootSupport n p k l,‖A i‖^2)*(∑ i∈WilsonConditionalWinding.pairRootSupport n p k l,‖C i‖) := by
  let S := WilsonConditionalWinding.pairRootSupport n p k l
  let P := WilsonConditionalThird.projectSupport n S
  let F := fun X : Tangent n => pairTerm n j V p k l X
  have he : F=F ∘ P := by
    funext X
    apply pairTerm_depends n j V p k l
    intro i hi
    change i∈S at hi
    change X i=WilsonConditionalThird.projectSupport n S X i
    simp only [WilsonConditionalThird.projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 3 F B=
      (iteratedFDeriv ℝ 3 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _ = iteratedFDeriv ℝ 3 (F ∘ P) B := congrArg (fun f => iteratedFDeriv ℝ 3 f B) he
      _ = _ := P.iteratedFDeriv_comp_right (pairTerm_smooth n j V p k l) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖≤1 := by
    dsimp only [P]
    rw [WilsonConditionalThird.projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hbound := WilsonConditionalWinding.pairTerm_response n j V (P B) hPB p k l 3
  norm_num only [show (3:ℝ)^3=27 by norm_num] at hbound
  change |iteratedFDeriv ℝ 3 F B ![A,A,C]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := (iteratedFDeriv ℝ 3 F (P B)).le_opNorm (fun i : Fin 3 => P (![A,A,C] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] at hh
  have hp : ‖P A‖*‖P A‖≤∑ i∈S,‖A i‖^2 := by
    simpa only [←sq] using WilsonConditionalThird.projectSupport_square n S A
  have hc : ‖P C‖≤∑ i∈S,‖C i‖ := WilsonConditionalThird.projectSupport_norm n S C
  have hprod : ‖P A‖*‖P A‖*‖P C‖≤(∑ i∈S,‖A i‖^2)*(∑ i∈S,‖C i‖) := by
    exact mul_le_mul hp hc (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact hh.trans ((mul_le_mul hbound hprod (by positivity)
    (mul_nonneg (by norm_num) (pairMajorant_nonneg _ _ _ _ _ _))).trans_eq (by ring))

private def cutoffPairQuadraticForm (n j : ℕ) (K : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (A C : Tangent n) : ℝ :=
  ∑p∈T,∑k∈K,∑l∈K,pairMajorant j p.2.1.1 p.2.1.2 k l r*
    (∑i∈WilsonConditionalWinding.pairRootSupport n p k l,‖A i‖^2)*
    (∑i∈WilsonConditionalWinding.pairRootSupport n p k l,‖C i‖)

private lemma cutoffPairQuadraticForm_nonneg (n j : ℕ) (K : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (A C : Tangent n) :
    0≤cutoffPairQuadraticForm n j K T r A C := by
  unfold cutoffPairQuadraticForm
  exact sum_nonneg (fun _p _=>sum_nonneg (fun _k _=>sum_nonneg (fun _l _=>
    mul_nonneg (mul_nonneg (pairMajorant_nonneg _ _ _ _ _ _) (sum_nonneg (fun _ _=>sq_nonneg _)))
      (sum_nonneg (fun _ _=>norm_nonneg _)))))

private lemma majorant_mul_root_card_le (n j : ℕ) (p : Plaquette 4 (doubleIndex n))
    (k l : Offset) (r : ℕ) :
    pairMajorant j p.2.1.1 p.2.1.2 k l r*((WilsonConditionalWinding.pairRootSupport n p k l).card:ℝ)≤
      pairMajorant j p.2.1.1 p.2.1.2 k l (r+1) := by
  apply (mul_le_mul_of_nonneg_left (show ((WilsonConditionalWinding.pairRootSupport n p k l).card:ℝ)≤(pairCost k l:ℝ)
    by exact_mod_cast WilsonConditionalWinding.pairRootSupport_card n p k l)
      (pairMajorant_nonneg _ _ _ _ _ _)).trans_eq
  unfold pairMajorant
  rw [pow_succ]
  ring

private lemma mean_cutoffPairQuadraticForm_le (n j : ℕ) (K : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ)
    (μ : Measure (Tangent n)) (b C : Tangent n) {m : ℝ} (hm : 0≤m)
    (hi : ∀S : Finset (RootIndex n),Integrable (fun X : Tangent n=>∑i∈S,‖X i-b i‖^2) μ)
    (hM : ∀S : Finset (RootIndex n),(∫X : Tangent n,∑i∈S,‖X i-b i‖^2 ∂μ)≤m*(S.card:ℝ)) :
    (∫X : Tangent n,cutoffPairQuadraticForm n j K T r (X-b) C ∂μ)≤
      m*(6*pairBudget (r+2))*(∑i,‖C i‖) := by
  let F:=Plaquette 4 (doubleIndex n) × K × K
  let S:=fun f : F=>WilsonConditionalWinding.pairRootSupport n f.1 f.2.1.val f.2.2.val
  let w:=fun f : F=>if f.1∈T then pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1.val f.2.2.val r else 0
  have hw (f : F) : 0≤w f := by
    dsimp only [w]
    split_ifs
    · exact pairMajorant_nonneg _ _ _ _ _ _
    · exact le_rfl
  have hrow (i : RootIndex n) : (∑f : F,if i∈S f then w f*((S f).card:ℝ) else 0)≤6*pairBudget (r+2) := by
    have hp (f : F) : (if i∈S f then w f*((S f).card:ℝ) else 0)≤
        if rootLink n i∈integerPairEdges f.1 f.2.1.val f.2.2.val then
          pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1.val f.2.2.val (r+1) else 0 := by
      dsimp only [S,w]
      simp only [WilsonConditionalWinding.mem_pairRootSupport]
      split_ifs <;> first
        | exact le_rfl
        | exact majorant_mul_root_card_le n j _ _ _ r
        | simpa only [zero_mul] using pairMajorant_nonneg j f.1.2.1.1 f.1.2.1.2 f.2.1.val f.2.2.val (r+1)
    apply (sum_le_sum (fun f _=>hp f)).trans
    change (∑f : Plaquette 4 (doubleIndex n) × K × K,if rootLink n i∈integerPairEdges f.1 f.2.1 f.2.2 then
      pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1 f.2.2 (r+1) else 0)≤_
    rw [sum_cutoff_pairs n K K (fun p k l=>if rootLink n i∈integerPairEdges p k l then
      pairMajorant j p.2.1.1 p.2.1.2 k l (r+1) else 0)]
    simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul,Nat.add_assoc] using
      integerPair_incidence_all n j K K (r+1) (η:=0) (by positivity [factorDecayRate_pos]) (rootLink n i)
  have hh:=Mettapedia.ProbabilityTheory.CompactGibbsLocalization.integral_supported_quadratic_le μ b C S w hm hw hi hM hrow
  have he (X : Tangent n) : (∑f : F,w f*(∑i∈S f,‖X i-b i‖^2)*(∑i∈S f,‖C i‖))=
      cutoffPairQuadraticForm n j K T r (X-b) C := by
    change (∑f : Plaquette 4 (doubleIndex n) × K × K,
      (if f.1∈T then pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1 f.2.2 r else 0)*
        (∑i∈WilsonConditionalWinding.pairRootSupport n f.1 f.2.1 f.2.2,‖X i-b i‖^2)*
        (∑i∈WilsonConditionalWinding.pairRootSupport n f.1 f.2.1 f.2.2,‖C i‖))=_
    rw [sum_cutoff_pairs n K K (fun p k l=>(if p∈T then pairMajorant j p.2.1.1 p.2.1.2 k l r else 0)*
      (∑i∈WilsonConditionalWinding.pairRootSupport n p k l,‖X i-b i‖^2)*
      (∑i∈WilsonConditionalWinding.pairRootSupport n p k l,‖C i‖))]
    simp [ite_mul,Finset.sum_ite_irrel,cutoffPairQuadraticForm,Pi.sub_apply]
  simpa only [he] using hh

private def cutoffPairEnergy (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (X : Tangent n) : ℝ :=
  ∑p∈T,∑k∈K,∑l∈K,pairTerm n j V p k l X

private lemma cutoffPairEnergy_smooth (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) : ContDiff ℝ ω (cutoffPairEnergy n j K V T) :=
  ContDiff.sum (fun p _=>ContDiff.sum (fun k _=>ContDiff.sum (fun l _=>pairTerm_smooth n j V p k l)))

private lemma cutoffPairEnergy_response (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) (r : ℕ) :
    iteratedFDeriv ℝ r (cutoffPairEnergy n j K V T) B=
      ∑p∈T,∑k∈K,∑l∈K,iteratedFDeriv ℝ r (pairTerm n j V p k l) B := by
  unfold cutoffPairEnergy
  rw [iteratedFDeriv_fun_sum_apply (fun p _=>
    ((ContDiff.sum (fun k _=>ContDiff.sum (fun l _=>pairTerm_smooth n j V p k l))).of_le (by simp)).contDiffAt)]
  apply sum_congr rfl
  intro p _
  rw [iteratedFDeriv_fun_sum_apply (fun k _=>
    ((ContDiff.sum (fun l _=>pairTerm_smooth n j V p k l)).of_le (by simp)).contDiffAt)]
  apply sum_congr rfl
  intro k _
  exact iteratedFDeriv_fun_sum_apply (fun l _=>(pairTerm_smooth n j V p k l).of_le (by simp) |>.contDiffAt)

private lemma cutoffPairEnergy_third_local (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A C : Tangent n) (hB : ∀ i,‖B i‖≤1) :
    |iteratedFDeriv ℝ 3 (cutoffPairEnergy n j K V T) B ![A,A,C]|≤27*cutoffPairQuadraticForm n j K T 3 A C := by
  rw [cutoffPairEnergy_response]
  simp only [_root_.sum_apply]
  calc
    _ ≤ ∑ p∈T,∑k∈K,∑l∈K,
      |iteratedFDeriv ℝ 3 (fun X : Tangent n => pairTerm n j V p k l X) B ![A,A,C]| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ =>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => abs_sum_le_sum_abs _ _))))
    _ ≤ ∑ p∈T,∑k∈K,∑l∈K,
      27*pairMajorant j p.2.1.1 p.2.1.2 k l 3*
        (∑ i∈WilsonConditionalWinding.pairRootSupport n p k l,‖A i‖^2)*(∑ i∈WilsonConditionalWinding.pairRootSupport n p k l,‖C i‖) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun k _ =>
        Finset.sum_le_sum (fun l _ => pairTerm_third_local n j V B A C hB p k l)))
    _ = _ := by
      unfold cutoffPairQuadraticForm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

private def cutoffHamiltonian (n j : ℕ) (K : Finset Offset) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (X : Tangent n) : ℝ :=
  hamiltonian n β α V X-t*β*cutoffEnergy n j K V T X

private lemma contDiffAt_cutoffHamiltonian_three (n j : ℕ) (K : Finset Offset) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n)
    (hB : ∀i,‖B i‖<Real.pi) : ContDiffAt ℝ 3 (cutoffHamiltonian n j K β α V T t) B :=
  (WilsonConditionalThird.contDiffAt_hamiltonian_three n β α V B hB).sub
    (((cutoffEnergy_smooth n j K V T).of_le (by norm_num : (3:ℕ∞ω)≤ω)).contDiffAt.const_smul (t*β))

private lemma cutoffHamiltonian_eq_wilsonSource_sub_pairs (n j : ℕ) (K : Finset Offset) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    cutoffHamiltonian n j K β α V T t=
      (WilsonConditionalSources.sourceHamiltonian n β α V T (t*wilsonReserve))-
        (fun X : Tangent n=>(t*β) • cutoffPairEnergy n j K V T X) := by
  funext X
  unfold cutoffHamiltonian WilsonConditionalSources.sourceHamiltonian
  rw [cutoffEnergy_pairs]
  change hamiltonian n β α V X-t*β*(wilsonReserve*WilsonConditionalSources.selectedEnergy n V T X+
    cutoffPairEnergy n j K V T X)=_
  simp only [Pi.sub_apply,smul_eq_mul]
  ring

private theorem cutoffHamiltonian_third_local (n j : ℕ) (K : Finset Offset) {α β t : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖≤(1/66:ℝ)) :
    |iteratedFDeriv ℝ 3 (cutoffHamiltonian n j K β α V T t) B ![A,A,C]|≤
      (2*β*WilsonConditionalThird.factorThirdBudget)*(∑ f : FactorIndex n 0,
        (∑ i∈factorSupport n 0 f,‖A i‖^2)*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖A i‖^2*‖C i‖)+
      (27*t*β)*cutoffPairQuadraticForm n j K T 3 A C := by
  have ht1 : t≤1 := ht.trans (WilsonKineticResponse.sourceRate_le_seed.trans (by norm_num))
  have hreserve : wilsonReserve≤1 := by norm_num [wilsonReserve]
  have hbase := WilsonConditionalSources.sourceHamiltonian_third_local n hα0 hα8 hβ
    (mul_nonneg ht0 wilsonReserve_pos.le)
    ((mul_le_mul_of_nonneg_left hreserve ht0).trans (by simpa only [mul_one] using ht1))
    V T B A C hB
  have hp := cutoffPairEnergy_third_local n j K V T B A C (fun i => (hB i).trans (by norm_num))
  have hH := WilsonConditionalSources.contDiffAt_sourceHamiltonian_three n β α V T (t*wilsonReserve) B
    (fun i => (hB i).trans_lt (by linarith [Real.two_le_pi]))
  have hP := ((cutoffPairEnergy_smooth n j K V T).of_le (by simp : (3:ℕ∞ω)≤ω)).contDiffAt (x := B)
  rw [cutoffHamiltonian_eq_wilsonSource_sub_pairs,
    iteratedFDeriv_sub_apply hH (hP.const_smul (t*β)),iteratedFDeriv_const_smul_apply' hP]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  have hβ0 : 0≤β := by linarith only [hβ]
  have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg ht0 hβ0)
  have hterm : |t*β*iteratedFDeriv ℝ 3 (cutoffPairEnergy n j K V T) B ![A,A,C]|≤
      (27*t*β)*cutoffPairQuadraticForm n j K T 3 A C := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg hβ0]
    exact hmul.trans_eq (by ring)
  exact (abs_sub _ _).trans (add_le_add hbase hterm)

private lemma cutoff_score_remainder_local (n j : ℕ) (K : Finset Offset) {α β t : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (b X C : Tangent n)
    (hb : ∀ i,‖b i‖≤(1/66:ℝ)) (hX : ∀ i,‖X i‖≤(1/66:ℝ)) :
    |fderiv ℝ (cutoffHamiltonian n j K β α V T t) X C-
      fderiv ℝ (cutoffHamiltonian n j K β α V T t) b C-
      fderiv ℝ (fderiv ℝ (cutoffHamiltonian n j K β α V T t)) b (X-b) C|≤
      (2*β*WilsonConditionalThird.factorThirdBudget)*(∑ f : FactorIndex n 0,
        (∑ i∈factorSupport n 0 f,‖X i-b i‖^2)*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)+
      (27*t*β)*cutoffPairQuadraticForm n j K T 3 (X-b) C := by
  have hseg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (i : RootIndex n) : ‖(b+u • (X-b)) i‖≤(1/66:ℝ) :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) hu
  have hβ0 : 0≤β := by linarith only [hβ]
  have hK : 0≤(2*β*WilsonConditionalThird.factorThirdBudget)*(∑ f : FactorIndex n 0,
      (∑ i∈factorSupport n 0 f,‖X i-b i‖^2)*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)+
      (27*t*β)*cutoffPairQuadraticForm n j K T 3 (X-b) C := by
    positivity [WilsonConditionalThird.factorThirdBudget_pos,cutoffPairQuadraticForm_nonneg n j K T 3 (X-b) C]
  have hh := score_taylor_remainder_le (cutoffHamiltonian n j K β α V T t) b (X-b) C hK
    (fun u hu => contDiffAt_cutoffHamiltonian_three n j K β α V T t _
      (fun i => (hseg u hu i).trans_lt (by linarith [Real.two_le_pi])))
    (fun u hu => by simpa only [Pi.sub_apply] using
      cutoffHamiltonian_third_local n j K hα0 hα8 hβ ht0 ht V T _ (X-b) C (hseg u hu))
  simpa only [add_sub_cancel] using hh

private lemma cutoffHamiltonian_responses_tendsto (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n) (hB : ‖B‖<1)
    (r : ℕ) (hr : r≤2) :
    Tendsto (fun K : Finset Offset=>iteratedFDeriv ℝ r (cutoffHamiltonian n j K β α V T t) B) atTop
      (𝓝 (iteratedFDeriv ℝ r (sourceHamiltonian n j β α V T t) B)) := by
  have hH : ContDiffAt ℝ r (hamiltonian n β α V) B:=
    ((contDiffAt_sourceHamiltonian n j β α V ∅ 0 B hB).congr_of_eventuallyEq (by
      filter_upwards [] with X
      simp only [sourceHamiltonian,zero_mul,sub_zero])).of_le (by exact_mod_cast hr)
  have hBe : B∈Metric.ball (0 : Tangent n) 1:=by simpa only [Metric.mem_ball,dist_zero_right] using hB
  have hE : ContDiffAt ℝ r (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) B:=
    (((integerEnergy_smooth n j V T).of_le (by simp)) B hBe).contDiffAt (Metric.isOpen_ball.mem_nhds hBe)
  have hf (K : Finset Offset) : iteratedFDeriv ℝ r (cutoffHamiltonian n j K β α V T t) B=
      iteratedFDeriv ℝ r (hamiltonian n β α V) B-(t*β) • iteratedFDeriv ℝ r (cutoffEnergy n j K V T) B := by
    have heq : cutoffHamiltonian n j K β α V T t=(hamiltonian n β α V)-
      (fun X : Tangent n=>(t*β) • cutoffEnergy n j K V T X):=rfl
    rw [heq,iteratedFDeriv_sub_apply hH (((cutoffEnergy_smooth n j K V T).of_le (by simp)).contDiffAt.const_smul (t*β)),
      iteratedFDeriv_const_smul_apply' ((cutoffEnergy_smooth n j K V T).of_le (by simp)).contDiffAt]
  have heq : sourceHamiltonian n j β α V T t=(hamiltonian n β α V)-
      (fun X : Tangent n=>(t*β) • integerEnergy j T (rootedChart n V X)):=rfl
  simp_rw [hf]
  rw [heq,iteratedFDeriv_sub_apply hH (hE.const_smul (t*β)),iteratedFDeriv_const_smul_apply' hE]
  exact tendsto_const_nhds.sub ((cutoffEnergy_responses_tendsto n j V T r B hB).const_smul (t*β))

private lemma chart_integrable_score_remainder (n : ℕ) (μ : Measure (Tangent n)) [IsFiniteMeasure μ]
    (hmem : ∀ᵐX ∂μ,X∈Metric.closedBall (0 : Tangent n) calibratedRadius)
    (H : Tangent n→ℝ) (hH : ∀X,‖X‖<1→ContDiffAt ℝ 2 H X) (b C : Tangent n) :
    Integrable (fun X=>fderiv ℝ H X C-fderiv ℝ H b C-fderiv ℝ (fderiv ℝ H) b (X-b) C) μ := by
  have hd : ContinuousOn (fderiv ℝ H) (Metric.closedBall (0 : Tangent n) calibratedRadius) := by
    intro X hX
    have hn : ‖X‖≤calibratedRadius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hX
    exact ((hH X (hn.trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/66<1)))).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hc : ContinuousOn (fun X=>fderiv ℝ H X C-fderiv ℝ H b C-fderiv ℝ (fderiv ℝ H) b (X-b) C)
      (Metric.closedBall (0 : Tangent n) calibratedRadius) :=
    ((hd.clm_apply continuousOn_const).sub continuousOn_const).sub
      ((continuous_const.clm_apply (continuous_id.sub continuous_const)).clm_apply continuous_const).continuousOn
  have hi := hc.integrableOn_compact (μ:=μ) (isCompact_closedBall _ _)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hmem] at hi

def scoreRemainderBudget : ℝ := fluctuationEntropy*
  (2*33*67*WilsonConditionalThird.factorThirdBudget+2048*Real.exp 3+
    162*WilsonKineticResponse.sourceRate*pairBudget 5)

attribute [local irreducible] WilsonKineticResponse.sourceRate

lemma scoreRemainderBudget_pos : 0<scoreRemainderBudget := by
  have hD : 0≤pairBudget 5 := (pairBudget_pos 5).le
  unfold scoreRemainderBudget
  positivity [fluctuationEntropy_pos,WilsonConditionalThird.factorThirdBudget_pos,WilsonKineticResponse.sourceRate_pos]

/-- The absolute Taylor remainder is integrated under the actual
reference-sourced law, about that law's own stationary field. -/
theorem source_score_remainder_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b C : Tangent n)
    (hb : ‖b‖≤calibratedRadius) (hstat : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0) :
    (∫ X in Metric.closedBall 0 calibratedRadius,
      |fderiv ℝ (sourceHamiltonian n j β α V T t) X C-
        fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) b (X-b) C| *
        Real.exp (-sourceHamiltonian n j β α V T t X)) /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n j β α V T t X))≤
        scoreRemainderBudget*(∑ i,‖C i‖) := by
  let H := sourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let m := fluctuationEntropy/β
  let D (S : Finset (RootIndex n)) (X : Tangent n) := ∑ i∈S,‖X i-b i‖^2
  let L0 (X : Tangent n) := (2*β*WilsonConditionalThird.factorThirdBudget)*
    (∑ f : FactorIndex n 0,D (factorSupport n 0 f) X*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)
  have hβ0 : 0<β := by linarith only [hβ]
  have hm : 0≤m := div_nonneg fluctuationEntropy_pos.le hβ0.le
  have hK : IsCompact K := isCompact_closedBall _ _
  have hiD (S : Finset (RootIndex n)) : Integrable (D S) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      (D S) (by unfold D;fun_prop) hK 1).integrable le_rfl
  have hM (S : Finset (RootIndex n)) : (∫ X,D S X ∂μ)≤m*(S.card:ℝ) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact (source_second_moment_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat S).trans_eq (by dsimp only [m];ring)
  let R (cut : Finset Offset) (X : Tangent n) :=
    fderiv ℝ (cutoffHamiltonian n j cut β α V T t) X C-
      fderiv ℝ (cutoffHamiltonian n j cut β α V T t) b C-
      fderiv ℝ (fderiv ℝ (cutoffHamiltonian n j cut β α V T t)) b (X-b) C
  have hmem : ∀ᵐX ∂μ,X∈K :=
    (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_closedBall)
  have hprob : IsProbabilityMeasure μ := source_chart_probability n j β α V T t
  have hiR (cut : Finset Offset) : Integrable (R cut) μ :=
    chart_integrable_score_remainder n μ hmem _ (fun X hX=>
      (contDiffAt_cutoffHamiltonian_three n j cut β α V T t X (fun i=>
        ((norm_le_pi_norm X i).trans_lt hX).trans_le (by linarith [Real.two_le_pi]))).of_le (by norm_num)) b C
  have hbound (cut : Finset Offset) : (∫X,‖R cut X‖ ∂μ)≤scoreRemainderBudget*(∑i,‖C i‖) := by
    let P (X : Tangent n) := cutoffPairQuadraticForm n j cut T 3 (X-b) C
    let L (X : Tangent n) := L0 X+(27*t*β)*P X
    have hL0 : Continuous L0 := by unfold L0 D;fun_prop
    have hP : Continuous P := by unfold P cutoffPairQuadraticForm;fun_prop
    have hL : Continuous L := hL0.add (continuous_const.mul hP)
    have hiL0 : Integrable L0 μ :=
      (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X) L0 hL0 hK 1).integrable le_rfl
    have hiP : Integrable P μ :=
      (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X) P hP hK 1).integrable le_rfl
    have hmean0 := WilsonConditionalThird.factor_quadratic_mean_le n μ b C hm
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hβ0.le) WilsonConditionalThird.factorThirdBudget_pos.le)
      (by positivity : 0≤2048*Real.exp 3) hiD hM
    have hmeanP := mean_cutoffPairQuadraticForm_le n j cut T 3 μ b C hm hiD hM
    have hD : 0≤pairBudget 5 := (pairBudget_pos 5).le
    have hcoef : m*(33*67*(2*β*WilsonConditionalThird.factorThirdBudget)+2048*Real.exp 3)+
        (27*t*β)*(m*(6*pairBudget 5))≤scoreRemainderBudget := by
      have he : m*(33*67*(2*β*WilsonConditionalThird.factorThirdBudget)+2048*Real.exp 3)+
          (27*t*β)*(m*(6*pairBudget 5))=
          fluctuationEntropy*(2*33*67*WilsonConditionalThird.factorThirdBudget+
            (2048*Real.exp 3)*(1/β)+162*t*pairBudget 5) := by
        dsimp only [m]
        field_simp [hβ0.ne']
        ring
      rw [he]
      unfold scoreRemainderBudget
      apply mul_le_mul_of_nonneg_left _ fluctuationEntropy_pos.le
      have hfrac : 1/β≤(1:ℝ) := (div_le_one hβ0).mpr hβ
      have hh := mul_le_of_le_one_right (by positivity : 0≤2048*Real.exp 3) hfrac
      have htr := mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num : (0:ℝ)≤162) hD)
      nlinarith only [hh,htr]
    have hmeanL : (∫ X,L X ∂μ)≤scoreRemainderBudget*(∑ i,‖C i‖) := by
      change (∫ X,L0 X+(27*t*β)*P X ∂μ)≤_
      rw [integral_add hiL0 (hiP.const_mul (27*t*β)),integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hmeanP (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤27) ht0) hβ0.le)
      apply (add_le_add hmean0 hmul).trans
      have hsum : 0≤∑ i : RootIndex n,‖C i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg (C i))
      convert (mul_le_mul_of_nonneg_right hcoef hsum) using 1
      ring
    apply (integral_mono_ae (hiR cut).norm ((Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact
      volume (fun X=>-H X) L hL hK 1).integrable le_rfl) ?_).trans hmeanL
    filter_upwards [hmem] with X hX
    have hn : ‖X‖≤calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    simpa only [Real.norm_eq_abs,R,L,L0,P,D,WilsonDyadicGeometry.scaleIndex,
      SU2WilsonAveragedRootedHistory.NoiseIndex,SU2WilsonAveragedRootedHistory.noiseIndexFintype] using
      cutoff_score_remainder_local n j cut (by linarith only [hα4]) hα8 hβ ht0 ht V T b X C
        (fun i=>((norm_le_pi_norm b i).trans hb).trans (min_le_left _ _))
        (fun i=>((norm_le_pi_norm X i).trans hn).trans (min_le_left _ _))
  have hbn : ‖b‖<1 := hb.trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/66<1))
  have hlim : ∀ᵐX ∂μ,Tendsto (fun cut=>R cut X) atTop
      (𝓝 (fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C)) := by
    filter_upwards [hmem] with X hX
    have hn : ‖X‖<1 := ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX : ‖X‖≤calibratedRadius)).trans_lt
      ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/66<1))
    have hx := (continuous_eval_const ![C]).tendsto _ |>.comp
      (cutoffHamiltonian_responses_tendsto n j β α V T t X hn 1 (by norm_num))
    have hb1 := (continuous_eval_const ![C]).tendsto _ |>.comp
      (cutoffHamiltonian_responses_tendsto n j β α V T t b hbn 1 (by norm_num))
    have hb2 := (continuous_eval_const ![X-b,C]).tendsto _ |>.comp
      (cutoffHamiltonian_responses_tendsto n j β α V T t b hbn 2 (by norm_num))
    have hh := (hx.sub hb1).sub hb2
    simpa only [Function.comp_def,iteratedFDeriv_one_apply,iteratedFDeriv_two_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,hstat,_root_.zero_apply,sub_zero,H,R] using hh
  have hh := Mettapedia.ProbabilityTheory.WeightedMeanResponse.integrable_norm_le_of_tendsto μ
    R (fun X=>fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C)
    (mul_nonneg scoreRemainderBudget_pos.le (sum_nonneg (fun _ _=>norm_nonneg _))) hiR hlim hbound
  have hh1 := hh.2
  simp only [Real.norm_eq_abs] at hh1
  rwa [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg] at hh1
def sourceMeanScoreBudget : ℝ := boundaryScoreBudget+scoreRemainderBudget
lemma sourceMeanScoreBudget_pos : 0 < sourceMeanScoreBudget :=
  add_pos boundaryScoreBudget_pos scoreRemainderBudget_pos

theorem source_linear_response_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b C : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0) :
    |∫ X in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) b (X-b) C*
        Real.exp (-sourceHamiltonian n j β α V T t X)| /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n j β α V T t X)) ≤
        sourceMeanScoreBudget*(∑ i : RootIndex n,‖C i‖) := by
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (sourceHamiltonian n j β α V T t) X :=
    (contDiffAt_sourceHamiltonian_radius n j β α V T t X (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm X i).trans hX.le)).of_le (by norm_num)
  have hs := source_normalized_score_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat C
  have hr := source_score_remainder_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b C
    (hb.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))) hstat
  have hh := WilsonConditionalThird.chart_linear_response_le n (sourceHamiltonian n j β α V T t)
    hH b C (source_chart_partition_pos n j β α V T t) hs hr
  exact hh.trans_eq (by unfold sourceMeanScoreBudget;ring)



def sourceMeanBiasBudget : ℝ := sourceMeanScoreBudget*(4/centerGap)*Real.sqrt weightMass
lemma sourceMeanBiasBudget_pos : 0 < sourceMeanBiasBudget :=
  mul_pos (mul_pos sourceMeanScoreBudget_pos (div_pos (by norm_num) centerGap_pos)) (Real.sqrt_pos.mpr weightMass_pos)

/-- The signed mean displacement is controlled under every complete
source in the fixed interval, about that source's own stationary center. -/
theorem source_mean_norm_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0) :
    ‖∫ X : Tangent n,X-b
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun X => -sourceHamiltonian n j β α V T t X))‖ ≤ sourceMeanBiasBudget/β := by
  let H := sourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  have hi := source_chart_displacement_integrable n j β α V T t b
  have hZ := source_chart_partition_pos n j β α V T t
  have hβ0 : 0<β := by linarith only [hβ]
  have hbn (i : RootIndex n) : ‖b i‖≤calibratedRadius :=
    ((norm_le_pi_norm b i).trans hb).trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ)≤2))
  have hlinear (C : Tangent n) : |∫X,fderiv ℝ (fderiv ℝ H) b (X-b) C ∂μ|≤
      sourceMeanScoreBudget*(∑i,‖C i‖) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg,abs_div,abs_of_pos hZ]
    exact source_linear_response_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b C hb hstat
  have hh := Mettapedia.ProbabilityTheory.WeightedMeanResponse.mean_norm_le μ b
    (fderiv ℝ (fderiv ℝ H) b) hi
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num))
    sourceMeanScoreBudget_pos.le weightMass_pos.le (WilsonConditionalWindingSource.weight n)
    (fun o i=>(WilsonConditionalWindingSource.weight_pos n o i).le) (WilsonConditionalWindingSource.weight_self n) (WilsonConditionalWindingSource.weight_mass_le n)
    (fun o A=>weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V b A hbn hV T o) hlinear
  exact hh.trans_eq (by unfold sourceMeanBiasBudget;field_simp)




private lemma pairMajorant_sum_le (j : ℕ) (K : Finset Offset) (μ ν : Fin 4) (r : ℕ) :
    (∑k∈K,∑l∈K,pairMajorant j μ ν k l r)≤pairBudget r := by
  simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul,pairBudget] using
    pairMajorant_weighted j μ ν K K r (η:=0) (by positivity [factorDecayRate_pos])

private def cutoffPairSquareForm (n j : ℕ) (K : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (A : Tangent n) : ℝ :=
  ∑p∈T,∑k∈K,∑l∈K,pairMajorant j p.2.1.1 p.2.1.2 k l r*
    ∑i∈WilsonConditionalWinding.pairRootSupport n p k l,‖A i‖^2

private lemma cutoffPairSquareForm_nonneg (n j : ℕ) (K : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ) (A : Tangent n) :
    0≤cutoffPairSquareForm n j K T r A :=
  sum_nonneg (fun _p _=>sum_nonneg (fun _k _=>sum_nonneg (fun _l _=>
    mul_nonneg (pairMajorant_nonneg _ _ _ _ _ _) (sum_nonneg (fun _ _=>sq_nonneg _)))))
private lemma cutoffPairEnergy_hessian_local_sum (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀ i,‖B i‖≤1) :
    |iteratedFDeriv ℝ 2 (cutoffPairEnergy n j K V T) B ![A,A]|≤9*cutoffPairSquareForm n j K T 2 A := by
  rw [cutoffPairEnergy_response]
  simp only [_root_.sum_apply]
  calc
    _ ≤ ∑ p∈T,∑ y∈K,∑ z∈K,
      |iteratedFDeriv ℝ 2 (fun X : Tangent n => pairTerm n j V p y z X) B ![A,A]| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ =>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _))))
    _ ≤ ∑ p∈T,∑ y∈K,∑ z∈K,
      (9*pairMajorant j p.2.1.1 p.2.1.2 y z 2)*
        (∑ i∈WilsonConditionalWinding.pairRootSupport n p y z,‖A i‖^2) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun y _ =>
        Finset.sum_le_sum (fun z _ => WilsonConditionalWinding.pairTerm_hessian_local n j V B A hB p y z)))
    _ = 9*(∑ p∈T,∑ y∈K,∑ z∈K,
      pairMajorant j p.2.1.1 p.2.1.2 y z 2*(∑ i∈WilsonConditionalWinding.pairRootSupport n p y z,‖A i‖^2)) := by
      simp only [Finset.mul_sum,mul_assoc]
    _ = _ := rfl

private lemma cutoffPairEnergy_value_remainder_local (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b X : Tangent n)
    (hb : ∀ i,‖b i‖≤1) (hX : ∀ i,‖X i‖≤1) :
    |cutoffPairEnergy n j K V T X-cutoffPairEnergy n j K V T b-fderiv ℝ (cutoffPairEnergy n j K V T) b (X-b)|≤
      9*cutoffPairSquareForm n j K T 2 (X-b) := by
  have hseg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (i : RootIndex n) : ‖(b+u • (X-b)) i‖≤1 :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) hu
  have hh := quadratic_taylor_remainder_le (cutoffPairEnergy n j K V T) b (X-b)
    (K := 9*cutoffPairSquareForm n j K T 2 (X-b))
    (mul_nonneg (by norm_num) (cutoffPairSquareForm_nonneg n j K T 2 (X-b)))
    (fun u hu => ((cutoffPairEnergy_smooth n j K V T).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt)
    (fun u hu => cutoffPairEnergy_hessian_local_sum n j K V T _ (X-b) (hseg u hu))
  simpa only [add_sub_cancel] using hh


private lemma cutoffEnergy_fderiv_bound (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) (hB : ∀i,‖B i‖≤1/66) :
    ‖fderiv ℝ (cutoffEnergy n j K V T) B‖≤referenceFirstBudget*(T.card:ℝ) := by
  rw [←norm_iteratedFDeriv_one,cutoffEnergy_response]
  have hp : ‖∑p∈T,∑k∈K,∑l∈K,iteratedFDeriv ℝ 1 (pairTerm n j V p k l) B‖≤
      (3*WilsonKineticResponse.pairResponseBudget 1)*(T.card:ℝ) := by
    calc
      _ ≤ ∑p∈T,∑k∈K,∑l∈K,‖iteratedFDeriv ℝ 1 (pairTerm n j V p k l) B‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun p _=>(norm_sum_le _ _).trans
          (sum_le_sum (fun k _=>norm_sum_le _ _))))
      _ ≤ ∑p∈T,∑k∈K,∑l∈K,3*pairMajorant j p.2.1.1 p.2.1.2 k l 1 :=
        sum_le_sum (fun p _=>sum_le_sum (fun k _=>sum_le_sum (fun l _=>by
          simpa only [pow_one] using pairTerm_response n j V B (fun i=>(hB i).trans (by norm_num)) p k l 1)))
      _ ≤ 3*(∑_p∈T,WilsonKineticResponse.pairResponseBudget 1) := by
        simp only [mul_sum]
        apply sum_le_sum
        intro p _
        simp only [←mul_sum]
        exact mul_le_mul_of_nonneg_left ((pairMajorant_sum_le j K p.2.1.1 p.2.1.2 1).trans
          (pairBudget_le 1 (by norm_num))) (by norm_num)
      _ = _ := by simp only [sum_const,nsmul_eq_mul];ring
  have hw := WilsonConditionalSources.selectedEnergy_fderiv_bound n V T B hB
  calc
    _ ≤ ‖wilsonReserve • iteratedFDeriv ℝ 1 (WilsonConditionalSources.selectedEnergy n V T) B‖+
        ‖∑p∈T,∑k∈K,∑l∈K,iteratedFDeriv ℝ 1 (pairTerm n j V p k l) B‖ := norm_add_le _ _
    _ ≤ wilsonReserve*(12*(T.card:ℝ))+(3*WilsonKineticResponse.pairResponseBudget 1)*(T.card:ℝ) := by
      apply add_le_add _ hp
      simpa only [norm_smul,Real.norm_of_nonneg wilsonReserve_pos.le,norm_iteratedFDeriv_one] using
        mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le
    _ = _ := by unfold referenceFirstBudget;ring

lemma integerEnergy_fderiv_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) (hB : ∀i,‖B i‖≤1/66) :
    ‖fderiv ℝ (fun X : Tangent n=>integerEnergy j T (rootedChart n V X)) B‖≤referenceFirstBudget*(T.card:ℝ) := by
  have hn : ‖B‖<1 := ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/66)).mpr hB).trans_lt (by norm_num)
  have hh := (cutoffEnergy_responses_tendsto n j V T 1 B hn).norm
  simp only [norm_iteratedFDeriv_one] at hh
  exact le_of_tendsto hh (Filter.Eventually.of_forall (fun K=>cutoffEnergy_fderiv_bound n j K V T B hB))

private lemma mean_cutoffPairSquareForm_le (n j : ℕ) (K : Finset Offset)
    (T : Finset (Plaquette 4 (doubleIndex n))) (r : ℕ)
    (μ : Measure (Tangent n)) (b : Tangent n) {m : ℝ} (hm : 0≤m)
    (hi : ∀S : Finset (RootIndex n),Integrable (fun X : Tangent n=>∑i∈S,‖X i-b i‖^2) μ)
    (hM : ∀S : Finset (RootIndex n),(∫X : Tangent n,∑i∈S,‖X i-b i‖^2 ∂μ)≤m*(S.card:ℝ)) :
    (∫X : Tangent n,cutoffPairSquareForm n j K T r (X-b) ∂μ)≤
      m*pairBudget (r+1)*(T.card:ℝ) := by
  let F:=Plaquette 4 (doubleIndex n) × K × K
  let S:=fun f : F=>WilsonConditionalWinding.pairRootSupport n f.1 f.2.1.val f.2.2.val
  let w:=fun f : F=>if f.1∈T then pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1.val f.2.2.val r else 0
  have hw (f : F) : 0≤w f := by
    dsimp only [w]
    split_ifs
    · exact pairMajorant_nonneg _ _ _ _ _ _
    · exact le_rfl
  have hcoef : (∑f : F,w f*((S f).card:ℝ))≤pairBudget (r+1)*(T.card:ℝ) := by
    have he : (∑f : F,w f*((S f).card:ℝ))=
        ∑p∈T,∑k∈K,∑l∈K,pairMajorant j p.2.1.1 p.2.1.2 k l r*
          ((WilsonConditionalWinding.pairRootSupport n p k l).card:ℝ) := by
      change (∑f : Plaquette 4 (doubleIndex n) × K × K,(if f.1∈T then
        pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1 f.2.2 r else 0)*
          ((WilsonConditionalWinding.pairRootSupport n f.1 f.2.1 f.2.2).card:ℝ))=_
      rw [sum_cutoff_pairs n K K (fun p k l=>(if p∈T then pairMajorant j p.2.1.1 p.2.1.2 k l r else 0)*
        ((WilsonConditionalWinding.pairRootSupport n p k l).card:ℝ))]
      simp [ite_mul,Finset.sum_ite_irrel]
    rw [he]
    calc
      _ ≤ ∑p∈T,∑k∈K,∑l∈K,pairMajorant j p.2.1.1 p.2.1.2 k l (r+1) :=
        sum_le_sum (fun p _=>sum_le_sum (fun k _=>sum_le_sum (fun l _=>majorant_mul_root_card_le n j p k l r)))
      _ ≤ ∑_p∈T,pairBudget (r+1) := sum_le_sum (fun p _=>pairMajorant_sum_le j K p.2.1.1 p.2.1.2 (r+1))
      _ = _ := by simp only [sum_const,nsmul_eq_mul];ring
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.integral_supported_square_le μ b S w hw hi hM
  have hs := hh.trans (mul_le_mul_of_nonneg_left hcoef hm)
  have he (X : Tangent n) : (∑f : F,w f*∑i∈S f,‖X i-b i‖^2)=cutoffPairSquareForm n j K T r (X-b) := by
    change (∑f : Plaquette 4 (doubleIndex n) × K × K,(if f.1∈T then
      pairMajorant j f.1.2.1.1 f.1.2.1.2 f.2.1 f.2.2 r else 0)*
        (∑i∈WilsonConditionalWinding.pairRootSupport n f.1 f.2.1 f.2.2,‖X i-b i‖^2))=_
    rw [sum_cutoff_pairs n K K (fun p k l=>(if p∈T then pairMajorant j p.2.1.1 p.2.1.2 k l r else 0)*
      (∑i∈WilsonConditionalWinding.pairRootSupport n p k l,‖X i-b i‖^2))]
    simp [ite_mul,Finset.sum_ite_irrel,cutoffPairSquareForm,Pi.sub_apply]
  simpa only [he,mul_assoc] using hs

private lemma cutoffEnergy_value_remainder_local (n j : ℕ) (K : Finset Offset) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b X : Tangent n)
    (hb : ∀i,‖b i‖≤1) (hX : ∀i,‖X i‖≤1) :
    |cutoffEnergy n j K V T X-cutoffEnergy n j K V T b-fderiv ℝ (cutoffEnergy n j K V T) b (X-b)|≤
      (144*wilsonReserve)*(∑p∈T,∑i∈factorSupport n 0 (.inl p),‖X i-b i‖^2)+
        9*cutoffPairSquareForm n j K T 2 (X-b) := by
  let W := WilsonConditionalSources.selectedEnergy n V T
  let P := cutoffPairEnergy n j K V T
  have heq : cutoffEnergy n j K V T=(fun A : Tangent n=>wilsonReserve*W A)+P := cutoffEnergy_pairs n j K V T
  have hdW := (WilsonConditionalSources.contDiff_selectedEnergy n V T).differentiable (by simp)
  have hdP := (cutoffPairEnergy_smooth n j K V T).differentiable (by simp)
  have hident : cutoffEnergy n j K V T X-cutoffEnergy n j K V T b-fderiv ℝ (cutoffEnergy n j K V T) b (X-b)=
      wilsonReserve*(W X-W b-fderiv ℝ W b (X-b))+(P X-P b-fderiv ℝ P b (X-b)) := by
    rw [heq,fderiv_add (hdW.const_mul wilsonReserve).differentiableAt hdP.differentiableAt,
      fderiv_const_mul hdW.differentiableAt]
    simp only [Pi.add_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  have hw : |W X-W b-fderiv ℝ W b (X-b)|≤144*(∑p∈T,∑i∈factorSupport n 0 (.inl p),‖X i-b i‖^2) := by
    have hfd : fderiv ℝ W b=∑p∈T,fderiv ℝ (fun A : Tangent n=>finePlaquetteMark n 0 V p A) b := by
      change fderiv ℝ (fun A : Tangent n=>∑p∈T,finePlaquetteMark n 0 V p A) b=_
      apply fderiv_fun_sum
      intro p _
      exact ((contDiff_finePlaquetteMark n 0 V p).differentiable (by simp)).differentiableAt
    rw [hfd]
    change |(∑p∈T,finePlaquetteMark n 0 V p X)-(∑p∈T,finePlaquetteMark n 0 V p b)-
      (∑p∈T,fderiv ℝ (fun A : Tangent n=>finePlaquetteMark n 0 V p A) b) (X-b)|≤_
    simp only [_root_.sum_apply,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _=>
      WilsonConditionalThird.finePlaquetteMark_remainder_local n V b X hb hX p)).trans_eq (by simp only [mul_sum]))
  rw [hident]
  apply ((abs_add_le _ _).trans (add_le_add
    (by simpa only [abs_mul,abs_of_pos wilsonReserve_pos] using mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le)
    (cutoffPairEnergy_value_remainder_local n j K V T b X hb hX))).trans_eq
  ring

def referenceMeanBudget : ℝ := referenceFirstBudget*sourceMeanBiasBudget+
  (4752*wilsonReserve+9*pairBudget 3)*fluctuationEntropy
lemma referenceMeanBudget_pos : 0<referenceMeanBudget := by
  unfold referenceMeanBudget
  positivity [referenceFirstBudget_pos,sourceMeanBiasBudget_pos,wilsonReserve_pos,pairBudget_pos 3,fluctuationEntropy_pos]

/-- The complete reference is tested under the actual fully inserted
source law. Source anchors and test anchors are independent. -/
theorem source_reference_mean_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖≤calibratedRadius/2) (hstat : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0)
    (P : Finset (Plaquette 4 (doubleIndex n))) :
    β*|(∫X : Tangent n,integerEnergy j P (rootedChart n V X)
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun X=>-sourceHamiltonian n j β α V T t X)))-integerEnergy j P (rootedChart n V b)|≤
      referenceMeanBudget*(P.card:ℝ) := by
  let H := sourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X=>-H X)
  let F (X : Tangent n) := integerEnergy j P (rootedChart n V X)
  let d : Tangent n→L[ℝ]ℝ := fderiv ℝ F b
  let R (cut : Finset Offset) (X : Tangent n) := cutoffEnergy n j cut V P X-
    cutoffEnergy n j cut V P b-fderiv ℝ (cutoffEnergy n j cut V P) b (X-b)
  let G (X : Tangent n) := |F X-F b-d (X-b)|
  let M := fluctuationEntropy/β
  let Cval := (4752*wilsonReserve+9*pairBudget 3)*fluctuationEntropy
  have : IsProbabilityMeasure μ := source_chart_probability n j β α V T t
  have hβ0 : 0<β := by linarith only [hβ]
  have hM0 : 0≤M := div_nonneg fluctuationEntropy_pos.le hβ0.le
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbn : ‖b‖≤calibratedRadius := hb.trans (by linarith only [calibratedRadius_pos])
  have hb66 (i : RootIndex n) : ‖b i‖≤1/66 := ((norm_le_pi_norm b i).trans hbn).trans (min_le_left _ _)
  have hmem : ∀ᵐX ∂μ,X∈K := (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_closedBall)
  have hiD (S : Finset (RootIndex n)) : Integrable (fun X : Tangent n=>∑i∈S,‖X i-b i‖^2) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X=>-H X) _ (by fun_prop) hK 1).integrable le_rfl
  have hMD (S : Finset (RootIndex n)) : (∫X : Tangent n,∑i∈S,‖X i-b i‖^2 ∂μ)≤M*(S.card:ℝ) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact (source_second_moment_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hbn hstat S).trans_eq (by dsimp only [M];ring)
  have hiR (cut : Finset Offset) : Integrable (R cut) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X=>-H X) _
      (by unfold R;exact (((cutoffEnergy_smooth n j cut V P).continuous.sub continuous_const).sub
        (continuous_const.clm_apply (continuous_id.sub continuous_const)))) hK 1).integrable le_rfl
  have hbound (cut : Finset Offset) : (∫X,‖R cut X‖ ∂μ)≤Cval*(P.card:ℝ)/β := by
    let L (X : Tangent n) := (144*wilsonReserve)*(∑p∈P,∑i∈factorSupport n 0 (.inl p),‖X i-b i‖^2)+
      9*cutoffPairSquareForm n j cut P 2 (X-b)
    have hiL : Integrable L μ :=
      (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X=>-H X) _
        (by unfold L cutoffPairSquareForm;fun_prop) hK 1).integrable le_rfl
    have hMphys : (∫X : Tangent n,∑p∈P,∑i∈factorSupport n 0 (.inl p),‖X i-b i‖^2 ∂μ)≤33*M*(P.card:ℝ) := by
      erw [integral_finsetSum P (fun p _=>hiD (factorSupport n 0 (.inl p)))]
      calc
        _ ≤ ∑p∈P,M*((factorSupport n 0 (.inl p)).card:ℝ) := sum_le_sum (fun p _=>hMD _)
        _ ≤ ∑_p∈P,M*33 := sum_le_sum (fun p _=>mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_factorSupport_le n 0 (.inl p)) hM0)
        _ = _ := by simp only [sum_const,nsmul_eq_mul];ring
    have hMPair := mean_cutoffPairSquareForm_le n j cut P 2 μ b hM0 hiD hMD
    have hmean : (∫X,L X ∂μ)≤Cval*(P.card:ℝ)/β := by
      change (∫X,(144*wilsonReserve)*(∑p∈P,∑i∈factorSupport n 0 (.inl p),‖X i-b i‖^2)+
        9*cutoffPairSquareForm n j cut P 2 (X-b) ∂μ)≤_
      have hiPair : Integrable (fun X=>cutoffPairSquareForm n j cut P 2 (X-b)) μ :=
        (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X=>-H X)
          (fun X=>cutoffPairSquareForm n j cut P 2 (X-b)) (by unfold cutoffPairSquareForm;fun_prop) hK 1).integrable le_rfl
      erw [integral_add ((integrable_finsetSum P (fun p _=>hiD _)).const_mul _) (hiPair.const_mul 9),
        integral_const_mul,integral_const_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hMphys (by positivity [wilsonReserve_pos]))
        (mul_le_mul_of_nonneg_left hMPair (by norm_num : (0:ℝ)≤9))).trans_eq (by dsimp only [M,Cval];ring)
    apply (integral_mono_ae (hiR cut).norm hiL ?_).trans hmean
    filter_upwards [hmem] with X hX
    have hn : ‖X‖≤calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    simpa only [R,L,Real.norm_eq_abs] using cutoffEnergy_value_remainder_local n j cut V P b X
      (fun i=>(hb66 i).trans (by norm_num))
      (fun i=>((norm_le_pi_norm X i).trans hn).trans ((min_le_left _ _).trans (by norm_num)))
  have hlim : ∀ᵐX ∂μ,Tendsto (fun cut=>R cut X) atTop (𝓝 (F X-F b-d (X-b))) := by
    filter_upwards [hmem] with X hX
    have hnorm : ‖b‖<1 := hbn.trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/66<1))
    have hx := cutoffEnergy_tendsto n j V P X
    have hb0 := cutoffEnergy_tendsto n j V P b
    have hd := (continuous_eval_const ![X-b]).tendsto _ |>.comp
      (cutoffEnergy_responses_tendsto n j V P 1 b hnorm)
    simpa only [R,F,d,Function.comp_def,iteratedFDeriv_one_apply,Matrix.cons_val_zero] using (hx.sub hb0).sub hd
  have hRG := Mettapedia.ProbabilityTheory.WeightedMeanResponse.integrable_norm_le_of_tendsto μ R
    (fun X=>F X-F b-d (X-b)) (by dsimp only [Cval];positivity [wilsonReserve_pos,pairBudget_pos 3,fluctuationEntropy_pos]) hiR hlim hbound
  have hiG : Integrable G μ := by simpa only [G,Real.norm_eq_abs] using hRG.1.norm
  have hG : (∫X,G X ∂μ)≤Cval*(P.card:ℝ)/β := by simpa only [G,Real.norm_eq_abs] using hRG.2
  have hiF : Integrable F μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X=>-H X) _
      ((continuous_integerEnergy j P).comp (by unfold rootedChart;fun_prop)) hK 1).integrable le_rfl
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.abs_mean_sub_value_le μ F G b d hiF
    (source_chart_displacement_integrable n j β α V T t b) hiG (Filter.Eventually.of_forall (fun _=>le_rfl)) hG
  have hl := mul_le_mul (integerEnergy_fderiv_bound n j V P b hb66)
    (source_mean_norm_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat)
    (norm_nonneg _) ((mul_nonneg referenceFirstBudget_pos.le (Nat.cast_nonneg _)))
  have hfinal : |(∫X,F X ∂μ)-F b|≤referenceMeanBudget*(P.card:ℝ)/β :=
    hh.trans ((add_le_add hl le_rfl).trans_eq (by unfold referenceMeanBudget;dsimp only [Cval];ring))
  exact (mul_le_mul_of_nonneg_left hfinal hβ0.le).trans_eq (by field_simp [hβ0.ne'])

abbrev completeEnergy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) : Tangent n→ℝ :=
  fun X=>integerEnergy j T (rootedChart n V X)

lemma continuous_completeEnergy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Continuous (completeEnergy n j V T) :=
  (continuous_integerEnergy j T).comp (by unfold rootedChart;fun_prop)
lemma source_hessian_lower (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖≤calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (β*centerGap/4)*mass A≤fderiv ℝ (fderiv ℝ (sourceHamiltonian n j β α V T t)) B A A := by
  have hβ0 : 0<β := by linarith only [hβ]
  have hh := sourceHamiltonian_hessian_lower n j hα4 hα8 hp hβ0 hlarge ht0 ht V B A hB hV T
  have hm : 0≤mass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc := mul_nonneg (mul_nonneg hβ0.le centerGap_pos.le) hm
  nlinarith only [hh,hc]

theorem source_centers_lipschitz (n j : ℕ) {α β p t u : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b c : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hc : ‖c‖ ≤ calibratedRadius)
    (hbstat : fderiv ℝ (sourceHamiltonian n j β α V T t) b=0)
    (hcstat : fderiv ℝ (sourceHamiltonian n j β α V T u) c=0) :
    ‖c-b‖ ≤ ((4*referenceFirstBudget)*(T.card : ℝ)/centerGap)*|u-t| := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  let A := c-b
  have hseg (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+v • A) i‖ ≤ calibratedRadius :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le
      ((norm_le_pi_norm b i).trans hb) ((norm_le_pi_norm c i).trans hc) hv
  have heScale (v : Tangent n) : scale (fun _ : RootIndex n => (1:ℝ)) v=v := by
    funext i
    change (1:ℝ) • v i=v i
    exact one_smul ℝ (v i)
  have hg := weighted_gradient_lower_from (sourceHamiltonian n j β α V T t) (fun _ => 1) b A
    (fun v hv => contDiffAt_sourceHamiltonian_radius n j β α V T t _ calibratedRadius_pos.le
      (min_le_left _ _) (hseg v hv))
    (fun v hv => by
      simpa only [one_pow,heScale] using
        source_hessian_lower n j hα4 hα8 hp hβ hlarge ht0 ht V _ A (hseg v hv) hV T)
  have hec : b+A=c := by dsimp only [A];abel
  rw [hec,hbstat] at hg
  simp only [heScale,one_pow,_root_.zero_apply,sub_zero] at hg
  have hcc (i : RootIndex n) : ‖c i‖ ≤ calibratedRadius := (norm_le_pi_norm c i).trans hc
  have he : fderiv ℝ (sourceHamiltonian n j β α V T t) c A =
      (u-t)*β*fderiv ℝ (completeEnergy n j V T) c A := by
    have hcn : ‖c‖<1 := hc.trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/66<1))
    have h1 := sourceHamiltonian_fderiv n j β α V T t c A hcn
    have h2 := sourceHamiltonian_fderiv n j β α V T u c A hcn
    rw [hcstat] at h2
    simp only [_root_.zero_apply] at h2
    nlinarith only [h1,h2]
  rw [he] at hg
  have hf : (u-t)*β*fderiv ℝ (completeEnergy n j V T) c A ≤
      |u-t| *β*((referenceFirstBudget*(T.card : ℝ))*‖A‖) :=
    (le_abs_self ((u-t)*β*fderiv ℝ (completeEnergy n j V T) c A)).trans
    (by
      rw [abs_mul,abs_mul,abs_of_pos hβ0]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ (completeEnergy n j V T) c).le_opNorm A).trans
          (mul_le_mul_of_nonneg_right (integerEnergy_fderiv_bound n j V T c
            (fun i => (hcc i).trans (min_le_left _ _))) (norm_nonneg _)))
        (mul_nonneg (abs_nonneg _) hβ0.le))
  have hn := mul_le_mul_of_nonneg_left (norm_sq_le_mass A)
    (div_nonneg (mul_nonneg hβ0.le centerGap_pos.le) (by norm_num : (0:ℝ) ≤ 4))
  have hineq := hn.trans (hg.trans hf)
  have hcancel : (centerGap/4)*‖A‖^2 ≤ |u-t| *(referenceFirstBudget*(T.card : ℝ))*‖A‖ := by
    apply (mul_le_mul_iff_right₀ hβ0).mp
    nlinarith only [hineq]
  by_cases hz : A=0
  · rw [show c-b=A from rfl,hz,norm_zero]
    positivity [centerGap_pos,referenceFirstBudget_pos]
  · have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr hz
    have hl : (centerGap/4)*‖A‖ ≤ |u-t| *(referenceFirstBudget*(T.card : ℝ)) := by
      apply (mul_le_mul_iff_right₀ hnorm).mp
      nlinarith only [hcancel]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ centerGap_pos).mpr
    change ‖A‖*centerGap ≤ _
    nlinarith only [hl]


def chartPartition (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) : ℝ :=
  ∫ X : Tangent n in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n j β α V T t X)

def chartMinimum (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) : ℝ :=
  sInf (sourceHamiltonian n j β α V T t '' Metric.closedBall 0 calibratedRadius)

lemma chartMinimum_eq (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (b : Tangent n)
    (hb : b ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (sourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) b) :
    chartMinimum n j β α V T t=sourceHamiltonian n j β α V T t b := by
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ hb,?_⟩
  rintro y ⟨X,hX,rfl⟩
  exact hmin hX

lemma log_chartPartition_hasDerivAt (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    HasDerivAt (fun u => Real.log (chartPartition n j β α V T u))
      (β*∫ X : Tangent n,completeEnergy n j V T X
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X => -sourceHamiltonian n j β α V T t X))) t := by
  let H := hamiltonian n β α V
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let E (X : Tangent n) := β*completeEnergy n j V T X
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) : ContDiffAt ℝ 1 H X :=
    (contDiffAt_hamiltonian n β α V X (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm X i).trans hX.le)).of_le (by norm_num)
  obtain ⟨J,hJ,hJe⟩ := Mettapedia.ProbabilityTheory.LogConcave.exists_contDiff_extension_ball H
    (r := (calibratedRadius+1/66)/2) (R := 1/66)
    (by linarith only [calibratedRadius_pos])
    (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]) hH
  have he (X : Tangent n) (hX : X ∈ K) : J X=H X := by
    have hn : ‖X‖ ≤ calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    exact (hJe X (hn.trans_lt (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]))).self_of_nhds
  have hE0 (X : Tangent n) (hX : ‖X‖<(1/66:ℝ)) : ContDiffAt ℝ 1 E X := by
    have hmem : X∈Metric.ball (0 : Tangent n) 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hX.trans (by norm_num : (1:ℝ)/66<1)
    have hc : ContDiffAt ℝ 1 (completeEnergy n j V T) X :=
      (((integerEnergy_smooth n j V T).of_le (by norm_num : (1:ℕ∞ω)≤∞)) X hmem).contDiffAt
        (Metric.isOpen_ball.mem_nhds hmem)
    exact contDiffAt_const.mul hc
  obtain ⟨Q,hQ,hQe⟩ := Mettapedia.ProbabilityTheory.LogConcave.exists_contDiff_extension_ball E
    (r := (calibratedRadius+1/66)/2) (R := 1/66)
    (by linarith only [calibratedRadius_pos])
    (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]) hE0
  have heQ (X : Tangent n) (hX : X∈K) : Q X=E X := by
    have hn : ‖X‖≤calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    exact (hQe X (hn.trans_lt (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]))).self_of_nhds
  have hK : IsCompact K := isCompact_closedBall _ _
  have hZe (u : ℝ) : chartPartition n j β α V T u=∫ X in K,Real.exp (-J X+u*Q X) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro X hX
    dsimp only
    rw [he X hX,heQ X hX]
    congr 1
    unfold sourceHamiltonian E H completeEnergy
    ring
  have hd := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.hasDerivAt_compact_source K hK J Q hJ hQ t
  have hd' : HasDerivAt (chartPartition n j β α V T)
      (∫ X in K,Q X*Real.exp (-J X+t*Q X)) t := by
    simpa only [funext hZe] using hd
  have hlog := hd'.log (source_chart_partition_pos n j β α V T t).ne'
  have hcoef : (∫ X in K,Q X*Real.exp (-J X+t*Q X))/(chartPartition n j β α V T t) =
      β*(∫ X : Tangent n,completeEnergy n j V T X
        ∂((volume.restrict K).tilted (fun X => -sourceHamiltonian n j β α V T t X))) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg,←mul_div_assoc]
    change (∫ X in K,Q X*Real.exp (-J X+t*Q X))/(chartPartition n j β α V T t) =
      (β*(∫ X in K,completeEnergy n j V T X*Real.exp (-sourceHamiltonian n j β α V T t X)))/
        (chartPartition n j β α V T t)
    congr 1
    rw [←integral_const_mul]
    apply setIntegral_congr_fun hK.measurableSet
    intro X hX
    dsimp only
    rw [he X hX,heQ X hX]
    have heExp : -H X+t*E X= -sourceHamiltonian n j β α V T t X := by unfold H E sourceHamiltonian completeEnergy;ring
    rw [heExp]
    dsimp only [E]
    ring
  rwa [hcoef] at hlog

/-- The normalized regular-chart source entropy, with the exact movement
of the actual minimum retained. Constants precede the volume, background
and selected plaquettes. This does not reconstruct the chart complement. -/
theorem abs_log_partition_add_minimum_sub_le (p : ℝ) (hp : 0 ≤ p) {β α σ : ℝ}
    (hβ : sourceCenterThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ WilsonKineticResponse.sourceRate) (n j : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    |Real.log (chartPartition n j β α V T σ)-Real.log (chartPartition n j β α V T 0)-
      (chartMinimum n j β α V T 0-chartMinimum n j β α V T σ)| ≤
        referenceMeanBudget*σ*(T.card : ℝ) := by
  let I := Icc (0:ℝ) WilsonKineticResponse.sourceRate
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ1
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hex (u : ℝ) : ∃ b : Tangent n,u ∈ I →
      ‖b‖ ≤ calibratedRadius/2 ∧ fderiv ℝ (sourceHamiltonian n j β α V T u) b=0 ∧
        IsMinOn (sourceHamiltonian n j β α V T u) K b := by
    by_cases hu : u ∈ I
    · obtain ⟨b,_hb,hb2,hstat,hmin⟩ := exists_source_center p hp hβ hα4 hα8 hu.1 hu.2 n j V hV T
      refine ⟨b,fun _ => ⟨?_,hstat,hmin⟩⟩
      exact (pi_norm_le_iff_of_nonneg (div_nonneg calibratedRadius_pos.le (by norm_num : (0:ℝ) ≤ 2))).mpr hb2
    · exact ⟨0,fun h => False.elim (hu h)⟩
  choose b hb using hex
  have hbn (u : ℝ) (hu : u ∈ I) : ‖b u‖ ≤ calibratedRadius :=
    (hb u hu).1.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  have hmem (u : ℝ) (hu : u ∈ I) : b u ∈ K := by
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using hbn u hu
  have hC : 0 ≤ (4*referenceFirstBudget)*(T.card : ℝ)/centerGap := by positivity [centerGap_pos,referenceFirstBudget_pos]
  have hLip : LipschitzOnWith ⟨(4*referenceFirstBudget)*(T.card : ℝ)/centerGap,hC⟩ b I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hh := source_centers_lipschitz n j hα4 hα8 hp hβ1 hlarge hv.1 hv.2 V hV T
      (b v) (b u) (hbn v hv) (hbn u hu) (hb v hv).2.1 (hb u hu).2.1
    change dist (b u) (b v) ≤ ((4*referenceFirstBudget)*(T.card : ℝ)/centerGap)*dist u v
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hh
  have hbc : ContinuousOn b I := hLip.continuousOn
  let H := hamiltonian n β α V
  let E (X : Tangent n) := β*completeEnergy n j V T X
  let M (u : ℝ) := sourceHamiltonian n j β α V T u (b u)
  let f (u : ℝ) := Real.log (chartPartition n j β α V T u)+M u
  let d (u : ℝ) := β*((∫ X : Tangent n,completeEnergy n j V T X
    ∂((volume.restrict K).tilted (fun X => -sourceHamiltonian n j β α V T u X)))-completeEnergy n j V T (b u))
  have hEc : ContinuousOn (fun u => E (b u)) I :=
    (continuous_const.mul (continuous_completeEnergy n j V T)).comp_continuousOn hbc
  have hMd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt M (-E (b u)) I u := by
    have hh := Mettapedia.Analysis.ParametricMinimum.hasDerivWithinAt_minimum H E K b I u hu hmem
      (fun v hv => by
        have he : (fun z => H z-v*E z)=sourceHamiltonian n j β α V T v := by
          funext z
          unfold H E sourceHamiltonian completeEnergy
          ring
        rw [he]
        exact (hb v hv).2.2)
      (hEc u hu)
    simpa only [M,H,E,sourceHamiltonian,mul_assoc] using hh
  have hfd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt f (d u) I u := by
    have hh := (log_chartPartition_hasDerivAt n j β α V T u).hasDerivWithinAt.add (hMd u hu)
    change HasDerivWithinAt (fun v => Real.log (chartPartition n j β α V T v)+M v) (d u) I u
    have he : d u=(β*∫ X : Tangent n,completeEnergy n j V T X
        ∂((volume.restrict K).tilted (fun X => -sourceHamiltonian n j β α V T u X)))+(-E (b u)) := by
      dsimp only [d,E]
      ring
    rw [he]
    exact hh
  have hdb (u : ℝ) (hu : u ∈ I) : |d u| ≤ referenceMeanBudget*(T.card : ℝ) := by
    have hh := source_reference_mean_le n j hα4 hα8 hp hβ1 hlarge hu.1 hu.2 V hV T
      (b u) (hb u hu).1 (hb u hu).2.1 T
    simpa only [d,completeEnergy,abs_mul,abs_of_pos hβ0] using hh
  have hfc : ContinuousOn f I := fun u hu => (hfd u hu).continuousWithinAt
  have hAt (u : ℝ) (hu : u ∈ interior I) : HasDerivAt f (d u) u :=
    (hfd u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
  have hzero : (0:ℝ) ∈ I := ⟨le_rfl,WilsonKineticResponse.sourceRate_pos.le⟩
  have hsigma : σ ∈ I := ⟨hσ0,hσ⟩
  have hup := (convex_Icc (0:ℝ) WilsonKineticResponse.sourceRate).image_sub_le_mul_sub_of_deriv_le hfc
    (fun u hu => (hAt u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hAt u hu).deriv];exact (abs_le.mp (hdb u (interior_subset hu))).2)
    0 hzero σ hsigma hσ0
  have hdown := (convex_Icc (0:ℝ) WilsonKineticResponse.sourceRate).image_sub_le_mul_sub_of_deriv_le
    (C := referenceMeanBudget*(T.card : ℝ)) hfc.neg
    (fun u hu => (hAt u hu).neg.differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hAt u hu).neg.deriv]
      have hh := (abs_le.mp (hdb u (interior_subset hu))).1
      linarith only [hh])
    0 hzero σ hsigma hσ0
  have hm0 := chartMinimum_eq n j β α V T 0 (b 0) (hmem 0 hzero) (hb 0 hzero).2.2
  have hmσ := chartMinimum_eq n j β α V T σ (b σ) (hmem σ hsigma) (hb σ hsigma).2.2
  have he : Real.log (chartPartition n j β α V T σ)-Real.log (chartPartition n j β α V T 0)-
      (chartMinimum n j β α V T 0-chartMinimum n j β α V T σ)=f σ-f 0 := by
    rw [hm0,hmσ]
    dsimp only [f,M]
    ring
  rw [he]
  simp only [Pi.neg_apply,sub_zero] at hup hdown
  apply abs_le.mpr
  constructor <;> nlinarith only [hup,hdown]


/-- One fixed entropy constant for the frozen positive-reference source. -/
def conditionalReferenceEntropyBudget : ℝ := referenceMeanBudget*WilsonKineticResponse.sourceRate
lemma conditionalReferenceEntropyBudget_pos : 0<conditionalReferenceEntropyBudget :=
  mul_pos referenceMeanBudget_pos WilsonKineticResponse.sourceRate_pos

/-- The actual normalized primitive chart law obeys the fixed-reference
source comparison after retaining the exact change of minimum. Constants
and the coupling threshold precede volume, reference depth and background.
Generated remainders, source-complement activities and cancellation of
this minimum shift against retained interactions are separate inputs. -/
theorem calibrated_chart_reference_source_entropy (p : ℝ) (hp : 0≤p) {β α : ℝ}
    (hβ : sourceCenterThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n j : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    |Real.log (chartPartition n j β α V T WilsonKineticResponse.sourceRate)-
      Real.log (chartPartition n j β α V T 0)-
      (chartMinimum n j β α V T 0-chartMinimum n j β α V T WilsonKineticResponse.sourceRate)|≤
      conditionalReferenceEntropyBudget*(T.card:ℝ) :=
  abs_log_partition_add_minimum_sub_le p hp hβ hα4 hα8 WilsonKineticResponse.sourceRate_pos.le
    le_rfl n j V hV T


end Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingEntropy
