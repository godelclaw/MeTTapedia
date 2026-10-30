/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHaarCompensation

/-!
# Quadratic score cancellation for selected current Wilson marginals

An arbitrary selected root set is held at the identity while every
complementary variable, at every finer level, keeps its full Haar integral.
The cost and law are exactly the existing free marginal fiber cost and law;
their density and normalization are not replaced by Gaussian expressions.

For nonnegative beta,alpha, every finite volume and depth, every selected
set and arbitrary source and complementary-shift frames, a smooth Haar score
correction has zero value and first jet and cancels the complete quadratic
noise jet of the actual score. Thus subtracting the retained linear score
leaves a germ with vanishing jets through order two. No uniform cubic
remainder bound is asserted.

The corrected score has zero mean under the unchanged complementary law.
Its full second moment remains in the selected signed Hessian, with both
additional derivative contacts. The selected logarithmic Haar factor still
adds exactly two thirds of the selected tangent mass. These identities hold
for every real beta,alpha when a correction is supplied. The positive
finite-dimensional solve uses nonnegative beta,alpha and the identity
reference; it does not assume a generated-law gap.

The current subset may be any selected set of the complete history index.
The history uses j+1 primitive eliminations with common parameters. Spatial
coefficient bounds, curved and nontrivial flat-holonomy backgrounds, sourced
regional normalizers, bad-field interfaces and a positive uniform signed
reserve remain analytic obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace ENNReal NNReal
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreNormalForm
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory SU2WilsonAveragedLaplace
open SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedSmallFieldHessian
open WilsonHaarCompensation WilsonCurrentWard
open Mettapedia.ProbabilityTheory.LogConcave

abbrev Complement (n j : ℕ) (S : Finset (NoiseIndex n j)):= {i : NoiseIndex n j // i∉S}

def complementL {n j : ℕ} (S : Finset (NoiseIndex n j)) :
    (Complement n j S→Vector)→L[ℝ] HistoryTangent n j:=
  (joinSelectedLinear S).comp (ContinuousLinearMap.inr ℝ _ _)

lemma complementL_apply {n j : ℕ} (S : Finset (NoiseIndex n j))
    (B : Complement n j S→Vector) (i : NoiseIndex n j) :
    complementL S B i=(if h : i∈S then 0 else B ⟨i,h⟩) :=rfl

lemma complementL_halfTurn {n j : ℕ} (S : Finset (NoiseIndex n j))
    (B : Complement n j S→Vector) (k : Fin 3) :
    complementL S (piHalfTurn k B)=piHalfTurn k (complementL S B) :=by
  funext i
  simp only [complementL_apply,piHalfTurn_apply]
  split_ifs <;> simp only [map_zero]

lemma complementL_axis {n j : ℕ} (S : Finset (NoiseIndex n j))
    (b : Complement n j S→ℝ) (k : Fin 3) :
    complementL S (axisField k b)=axisField k (fun i=>if h:i∈S then 0 else b ⟨i,h⟩) :=by
  funext i
  simp only [complementL_apply,axisField]
  split_ifs <;> simp only [zero_smul]

lemma compensatedCost_eq_full (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m B : Complement n j S→Vector) (t : ℝ) :
    compensatedCost n j β α S A m (t,B)=WilsonHaarSchurResponse.cost n j β α 1
      (0 : WilsonHaarSchurResponse.CoarseTangent n) (joinSelectedLinear S (A,m)) (t,complementL S B) :=by
  have hV0 : WilsonHaarSchurResponse.coarseRay n 1 (0 : WilsonHaarSchurResponse.CoarseTangent n) t=1 :=by
    funext e
    change expChart (t • vectorL (imaginary (0 : Vector)))*1=1
    simp
  unfold compensatedCost WilsonHaarSchurResponse.cost
  rw [freeHistory_one_eq_fixedRootMap,hV0]
  apply congrArg (fun u=>historyCost n j β α (1,fixedRootMap n j 1 u))
  funext i
  change (if h : i∈S then expChart (t • A ⟨i,h⟩) else expChart (t • m ⟨i,h⟩)*expChart (B ⟨i,h⟩))=
    expChart (t • (joinSelectedLinear S (A,m) i))*expChart (complementL S B i)
  change (if h : i∈S then expChart (t • A ⟨i,h⟩) else expChart (t • m ⟨i,h⟩)*expChart (B ⟨i,h⟩))=
    expChart (t • (if h : i∈S then A ⟨i,h⟩ else m ⟨i,h⟩))*expChart (if h : i∈S then 0 else B ⟨i,h⟩)
  split_ifs <;> simp only [expChart_zero,mul_one]

lemma contDiff_compensatedCost_all (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : Complement n j S→Vector) : ContDiff ℝ ω (compensatedCost n j β α S A m) :=by
  have he : compensatedCost n j β α S A m=fun p=>WilsonHaarSchurResponse.cost n j β α 1
      (0 : WilsonHaarSchurResponse.CoarseTangent n) (joinSelectedLinear S (A,m)) (p.1,complementL S p.2) :=by
    funext p
    exact compensatedCost_eq_full n j β α S A m p.2 p.1
  rw [he]
  exact (contDiff_translatedCost_all n j β α 1 0 (joinSelectedLinear S (A,m))).comp
    (contDiff_fst.prodMk ((complementL S).contDiff.comp contDiff_snd))

lemma compensatedScore_eq_full (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m B : Complement n j S→Vector) :
    compensatedScore n j β α S A m B=WilsonHaarSchurResponse.score n j β α 1 0
      (joinSelectedLinear S (A,m)) (complementL S B) :=by
  have hd1:=deriv_ray ((contDiff_compensatedCost_all n j β α S A m).differentiable (by simp))
    ((0:ℝ),B) ((1:ℝ),(0 : Complement n j S→Vector)) 0
  have hd2:=deriv_ray ((contDiff_translatedCost_all n j β α 1 0 (joinSelectedLinear S (A,m))).differentiable (by simp))
    ((0:ℝ),complementL S B) ((1:ℝ),(0 : HistoryTangent n j)) 0
  have he : (fun t : ℝ=>compensatedCost n j β α S A m (t,B))=
      fun t=>WilsonHaarSchurResponse.cost n j β α 1 0 (joinSelectedLinear S (A,m)) (t,complementL S B):=
    funext (compensatedCost_eq_full n j β α S A m B)
  have h1:deriv (fun t : ℝ=>compensatedCost n j β α S A m (t,B)) 0=compensatedScore n j β α S A m B:=by
    simpa [compensatedScore] using hd1
  have h2:deriv (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α 1 0
      (joinSelectedLinear S (A,m)) (t,complementL S B)) 0=
      WilsonHaarSchurResponse.score n j β α 1 0 (joinSelectedLinear S (A,m)) (complementL S B) :=by
    simpa [WilsonHaarSchurResponse.score] using hd2
  rw [he,h2] at h1
  exact h1.symm

lemma contDiff_compensatedScore_all (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : Complement n j S→Vector) : ContDiff ℝ ω (compensatedScore n j β α S A m) :=by
  have he : compensatedScore n j β α S A m=fun B=>WilsonHaarSchurResponse.score n j β α 1 0
      (joinSelectedLinear S (A,m)) (complementL S B):=funext (compensatedScore_eq_full n j β α S A m)
  rw [he]
  exact (contDiff_score_all n j β α 1 0 (joinSelectedLinear S (A,m))).comp (complementL S).contDiff

def fiberRawCost (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (B : Complement n j S→Vector) : ℝ:=
  freeMarginalFiberCost n j β α 1 (fun _=>1) S (0,B)

lemma fiberRawCost_eq_full (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (B : Complement n j S→Vector) :
    fiberRawCost n j β α S B=fixedChartCost n j β α 1 (complementL S B) :=by
  unfold fiberRawCost freeMarginalFiberCost freeCoordinateCost fixedChartCost fixedChart
  rw [freeHistory_one_eq_fixedRootMap]
  rfl

lemma contDiff_fiberRawCost (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :
    ContDiff ℝ ω (fiberRawCost n j β α S) :=by
  have he : fiberRawCost n j β α S=fun B=>fixedChartCost n j β α 1 (complementL S B):=
    funext (fiberRawCost_eq_full n j β α S)
  rw [he]
  exact (contDiff_fixedChartCost n j β α 1).comp (complementL S).contDiff

lemma law_fiberRawCost (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :
    law (fiberRawCost n j β α S)=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 :=rfl

lemma compensatedScore_sameColour_hessian_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : Complement n j S→Vector) (k : Fin 3) (b c : Complement n j S→ℝ) :
    fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A m)) 0 (axisField k b) (axisField k c)=0 :=by
  have he : compensatedScore n j β α S A m=fun B=>WilsonHaarSchurResponse.score n j β α 1 0
      (joinSelectedLinear S (A,m)) (complementL S B):=funext (compensatedScore_eq_full n j β α S A m)
  rw [he,hessian_comp_linear_apply _
    ((contDiff_score_all n j β α 1 0 (joinSelectedLinear S (A,m))).of_le (by simp)) (complementL S)]
  simp only [map_zero,complementL_axis]
  exact score_sameColour_hessian_zero n j β α 0 (joinSelectedLinear S (A,m)) k _ _

lemma fiberRawCost_first_zero {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) : fderiv ℝ (fiberRawCost n j β α S) 0=0 :=by
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 :=by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,SU2WilsonAssembly.Periodic.potential_one]
  have he : fiberRawCost n j β α S=fun B=>fixedChartCost n j β α 1 (complementL S B):=
    funext (fiberRawCost_eq_full n j β α S)
  ext B
  change fderiv ℝ (fiberRawCost n j β α S) 0 B=0
  rw [he,fderiv_comp_linear_apply _ ((contDiff_fixedChartCost n j β α 1).of_le (by simp)) (complementL S)]
  simp only [map_zero,fixedChartCost_first_zero hα hβ n j 1 hflat,_root_.zero_apply]

lemma fiberRawCost_hessian_nonneg {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (B : Complement n j S→Vector) :
    0≤fderiv ℝ (fderiv ℝ (fiberRawCost n j β α S)) 0 B B :=by
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 :=by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,SU2WilsonAssembly.Periodic.potential_one]
  have he : fiberRawCost n j β α S=fun B=>fixedChartCost n j β α 1 (complementL S B):=
    funext (fiberRawCost_eq_full n j β α S)
  rw [he,hessian_comp_linear_apply _ ((contDiff_fixedChartCost n j β α 1).of_le (by simp)) (complementL S)]
  simp only [map_zero]
  exact (mul_nonneg hβ (sq_nonneg _)).trans (fixedChartCost_hessian_lower hα hβ n j 1 hflat (complementL S B))

lemma fiberRawCost_halfTurn (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (i : Fin 3) (B : Complement n j S→Vector) :
    fiberRawCost n j β α S (piHalfTurn i B)=fiberRawCost n j β α S B :=by
  rw [fiberRawCost_eq_full,complementL_halfTurn,fixedChartCost_halfTurn,←fiberRawCost_eq_full]

lemma current_score_quadratic_normalForm {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) (m : Complement n j S→Vector) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A m+quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 :=by
  obtain ⟨C,hC,h0,h1,h2⟩:=exists_score_quadratic_normalForm _ _ (contDiff_fiberRawCost n j β α S)
    ((contDiff_compensatedScore_all n j β α S A m).of_le (by simp))
    (fiberRawCost_first_zero hα hβ n j S) (fiberRawCost_hessian_nonneg hα hβ n j S)
    (fiberRawCost_halfTurn n j β α S) (compensatedScore_sameColour_hessian_zero n j β α S A m)
  refine ⟨C,hC,h0,h1,?_⟩
  apply hessian_zero_of_diagonal _ _ h2
  exact ((contDiff_compensatedScore_all n j β α S A m).add
    (contDiff_quadraticCorrection _ (contDiff_fiberRawCost n j β α S) C)).of_le (by simp)

lemma contDiff_compensatedContact_all (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : Complement n j S→Vector) : ContDiff ℝ ω (compensatedContact n j β α S A m) :=by
  unfold compensatedContact
  exact ((((contDiff_compensatedCost_all n j β α S A m).fderiv_right
    (by simp : (ω:ℕ∞ω)+1≤ω)).fderiv_right (by simp : (ω:ℕ∞ω)+1≤ω)).comp
    (by fun_prop : ContDiff ℝ ω (fun b : Complement n j S→Vector=>((0:ℝ),b)))).clm_apply
      contDiff_const |>.clm_apply contDiff_const

lemma current_correction_mean_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) :
    (∫B,quadraticCorrection (fiberRawCost n j β α S) C B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 :=by
  rw [←law_fiberRawCost]
  exact quadraticCorrection_mean_zero _ (contDiff_fiberRawCost n j β α S) C

lemma current_corrected_score_mean_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : Complement n j S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) :
    (∫B,(compensatedScore n j β α S A m+quadraticCorrection (fiberRawCost n j β α S) C) B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 :=by
  let H:=fiberRawCost n j β α S
  let : IsProbabilityMeasure (law H):=law_probability H (contDiff_fiberRawCost n j β α S).continuous
  have hFi:= (law_memLp H _ (contDiff_compensatedScore_all n j β α S A m).continuous 1).integrable (by norm_num)
  have hUi:= (law_memLp H _ (contDiff_quadraticCorrection H (contDiff_fiberRawCost n j β α S) C).continuous 1).integrable (by norm_num)
  rw [law_fiberRawCost] at hFi hUi
  change (∫B,compensatedScore n j β α S A m B+quadraticCorrection H C B
    ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0
  rw [integral_add hFi hUi,compensated_score_mean_zero,current_correction_mean_zero,add_zero]

lemma current_corrected_signed_hessian (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : Complement n j S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) :
    fderiv ℝ (fderiv ℝ (freeMarginalCost n j β α 1 (fun _=>1) S)) 0 A A=
      (∫B,compensatedContact n j β α S A m B+2*fieldDerivative C (compensatedScore n j β α S A m) B+
        fieldDerivative C (quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)-
      ∫B,((compensatedScore n j β α S A m+quadraticCorrection (fiberRawCost n j β α S) C) B)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 :=by
  let H:=fiberRawCost n j β α S
  let f:=compensatedScore n j β α S A m
  let μ:=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0
  have hH:ContDiff ℝ ω H:=contDiff_fiberRawCost n j β α S
  let : IsProbabilityMeasure (law H):=law_probability H hH.continuous
  have hμ:law H=μ:=law_fiberRawCost n j β α S
  let : IsProbabilityMeasure μ:=by rw [←hμ];infer_instance
  have hf:ContDiff ℝ 1 f:=(contDiff_compensatedScore_all n j β α S A m).of_le (by simp)
  have hU:ContDiff ℝ 1 (quadraticCorrection H C):=(contDiff_quadraticCorrection H hH C).of_le (by simp)
  have hFmem:=law_memLp H f hf.continuous 2
  have hUmem:=law_memLp H _ hU.continuous 2
  rw [hμ] at hFmem hUmem
  have hcov : _root_.ProbabilityTheory.covariance f f μ=∫B,(f B)^2 ∂μ :=by
    rw [_root_.ProbabilityTheory.covariance_eq_sub hFmem hFmem]
    have hz : (∫B,f B ∂μ)=0:=compensated_score_mean_zero n j β α S A m
    rw [hz,zero_mul,sub_zero]
    simp only [pow_two,Pi.mul_apply]
  have hnewcov : _root_.ProbabilityTheory.covariance (f+quadraticCorrection H C)
      (f+quadraticCorrection H C) μ=∫B,((f+quadraticCorrection H C) B)^2 ∂μ :=by
    rw [_root_.ProbabilityTheory.covariance_eq_sub (hFmem.add hUmem) (hFmem.add hUmem)]
    have hz : (∫B,(f+quadraticCorrection H C) B ∂μ)=0:=current_corrected_score_mean_zero n j β α S A m C
    rw [hz,zero_mul,sub_zero]
    simp only [pow_two,Pi.mul_apply]
  have hh:=corrected_quadratic_covariance H f hH hf C
  rw [hμ,hcov,hnewcov] at hh
  have hCi:Integrable (compensatedContact n j β α S A m) (law H):=
    (law_memLp H _ (contDiff_compensatedContact_all n j β α S A m).continuous 1).integrable (by norm_num)
  have hDi:Integrable (fieldDerivative C f) (law H):=
    (law_memLp H _ (continuous_fieldDerivative C f hf) 1).integrable (by norm_num)
  have hDUi:Integrable (fieldDerivative C (quadraticCorrection H C)) (law H):=
    (law_memLp H _ (continuous_fieldDerivative C _ hU) 1).integrable (by norm_num)
  rw [hμ] at hCi hDi hDUi
  have he1:=integral_add (hCi.add (hDi.const_mul 2)) hDUi
  have he2:=integral_add hCi (hDi.const_mul 2)
  dsimp only [Pi.add_apply,H,f,μ] at he1 he2
  rw [compensated_signed_hessian,hh,he1,he2,integral_const_mul]
  ring

lemma current_corrected_coordinate_hessian (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : Complement n j S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) :
    deriv (deriv (fun t : ℝ=>selectedCoordinateCost n j β α S (t • A))) 0=
      (∫B,compensatedContact n j β α S A m B+2*fieldDerivative C (compensatedScore n j β α S A m) B+
        fieldDerivative C (quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)-
      (∫B,((compensatedScore n j β α S A m+quadraticCorrection (fiberRawCost n j β α S) C) B)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      (2/3:ℝ)*∑i,‖A i‖^2 :=by
  rw [selectedCoordinateCost_signed_second n j β α S A m,
    ←compensated_signed_hessian n j β α S A m,current_corrected_signed_hessian n j β α S A m C]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreNormalForm
