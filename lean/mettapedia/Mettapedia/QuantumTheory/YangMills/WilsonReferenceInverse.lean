/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceGram
import Mettapedia.Analysis.PositiveOperatorLowerBound

/-!
# Inverting the positive conditional reference with curvature-sized sources

The positive full-integer conditional Gram has an actual inverse on the
fixed curvature window of `WilsonConditionalReferenceGram`. Its weighted
inverse norm is at most `686*inverseBudget`; the quadratic form has the
same coercivity constant. Rates and constants precede volume, depth and
regular retained backgrounds.

Write `L = conditionalGramLoss`, `B_I = inverseBudget` and
`C_W = wilsonReserve + coefficientBudget^2`. The translated source has
squared norm at most `1536*C_W^2*fieldEnergy`. Replacing the exact inverse
by the full integer inverse filter in its source quadratic costs at most
`L*(686*B_I)*1536*C_W^2*theta*fieldEnergy`. This pays one reference error;
it does not identify the complete curved coarse Schur form or pay a
normalized source partition ratio under the generated nonlinear law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedRooted
open WilsonKineticWindingOperators WilsonConditionalInverse WilsonKineticWinding WilsonKineticReference WilsonCovariantCommutator
open Mettapedia.Analysis.PositiveOperatorLowerBound
abbrev RootHilbert (n : ℕ) := PiLp 2 (fun _ : RootIndex n => ℍ[ℝ])

def conditionalGramHilbert {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (f : RootHilbert n) : RootHilbert n := WithLp.toLp 2 (conditionalGram j U f)

lemma conditionalGramHilbert_symmetric {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (f g : RootHilbert n) : ⟪f,conditionalGramHilbert j U g⟫_ℝ=⟪g,conditionalGramHilbert j U f⟫_ℝ := by
  simp only [PiLp.inner_apply,conditionalGramHilbert]
  exact conditionalGram_symmetric j U f g

def conditionalGramLinear {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) : RootHilbert n →ₗ[ℝ] RootHilbert n :=
  linearOfPairing (conditionalGramHilbert j U) (conditionalGramHilbert_symmetric j U)

lemma conditionalGramLinear_positive {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) :
    (conditionalGramLinear j U).IsPositive := by
  refine ⟨?_,?_⟩
  · intro f g
    change ⟪conditionalGramHilbert j U f,g⟫_ℝ=⟪f,conditionalGramHilbert j U g⟫_ℝ
    rw [real_inner_comm,conditionalGramHilbert_symmetric]
  · intro f
    change 0≤⟪conditionalGramHilbert j U f,f⟫_ℝ
    rw [real_inner_comm]
    exact conditionalGram_nonneg j U f

lemma conditionalGram_quadratic_lower {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (f : RootHilbert n) :
    ‖f‖^2≤(686*inverseBudget)*⟪f,conditionalGramLinear j U f⟫_ℝ := by
  apply quadratic_lower_of_norm _ (conditionalGramLinear_positive j U) _
  intro g
  have h := conditionalGram_half_bound j U θ hθ hreg hθupper 0 le_rfl
    (by positivity [factorDecayRate_pos]) filterRate_pos.le 0 g
  simpa only [rootWeightedNorm_zero,WithLp.toLp_ofLp,conditionalGramLinear,linearOfPairing,conditionalGramHilbert,LinearMap.coe_mk,AddHom.coe_mk] using h

lemma conditionalGramLinear_bijective {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow) :
    Function.Bijective (conditionalGramLinear j U) := by
  have hi : Function.Injective (conditionalGramLinear j U) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    apply (WithLp.equiv 2 (RootIndex n → ℍ[ℝ])).injective
    apply conditionalGram_kernel_zero j U θ hθ hreg hθupper
    exact congrArg WithLp.ofLp hf
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def conditionalGramEquiv {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow) :
    RootHilbert n ≃ₗ[ℝ] RootHilbert n :=
  LinearEquiv.ofBijective (conditionalGramLinear j U)
    (conditionalGramLinear_bijective j U θ hθ hreg hθupper)

lemma conditionalGram_inverse_weighted {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (η : ℝ) (hη : 0≤η) (hηg : η≤2*(factorDecayRate/16)) (hηi : η≤filterRate)
    (o : Site 4 n) (f : RootHilbert n) :
    rootWeightedNorm η o ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f)≤
      (686*inverseBudget)*rootWeightedNorm η o f := by
  have h := conditionalGram_half_bound j U θ hθ hreg hθupper η hη hηg hηi o
    ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f)
  have he : conditionalGram j U ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f)=f :=
    congrArg WithLp.ofLp ((conditionalGramEquiv j U θ hθ hreg hθupper).apply_symm_apply f)
  rwa [he] at h

lemma conditionalGram_parametrix_error {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (η : ℝ) (hη : 0≤η) (hηg : η≤2*(factorDecayRate/16)) (hηi : η≤filterRate)
    (o : Site 4 n) (f : RootIndex n → ℍ[ℝ]) :
    rootWeightedNorm η o (rootFilter U (realInverseCoefficient j) (conditionalGram j U f)-f)≤
      conditionalGramLoss*θ*rootWeightedNorm η o f := by
  let A:=rootFilter U (realSymbolCoefficient j)
  let B:=rootFilterL U (realInverseCoefficient j) (summable_realInverse_abs j)
  have he := conditionalGram_principal_error j U θ hθ hreg η hη hηg o f
  have hi := inverseFilter_weighted U j η hη hηi o (conditionalGram j U f-A f)
  have hp := conditional_rootFilter_inverse_error U θ hθ hreg j η hη hηi o f
  have hb := hi.trans (mul_le_mul_of_nonneg_left he (by positivity [inverseBudget_pos]))
  have ht := rootWeightedNorm_sub_le η o (B (conditionalGram j U f-A f)) (f-B (A f))
  rw [map_sub,sub_sub_sub_cancel_right] at ht
  rw [rootWeightedNorm_sub_comm η o f (B (A f))] at ht
  change rootWeightedNorm η o (B (conditionalGram j U f-A f))≤_ at hb
  rw [map_sub] at hb
  have h := ht.trans (add_le_add hb hp)
  unfold conditionalGramLoss
  exact h.trans_eq (by ring)

lemma conditionalGram_inverse_error {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (η : ℝ) (hη : 0≤η) (hηg : η≤2*(factorDecayRate/16)) (hηi : η≤filterRate)
    (o : Site 4 n) (f : RootHilbert n) :
    rootWeightedNorm η o ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f-
      rootFilter U (realInverseCoefficient j) f)≤
      conditionalGramLoss*θ*(686*inverseBudget)*rootWeightedNorm η o f := by
  have hi := conditionalGram_inverse_weighted j U θ hθ hreg hθupper η hη hηg hηi o f
  have hp := conditionalGram_parametrix_error j U θ hθ hreg η hη hηg hηi o
    ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f)
  have he : conditionalGram j U ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f)=f :=
    congrArg WithLp.ofLp ((conditionalGramEquiv j U θ hθ hreg hθupper).apply_symm_apply f)
  rw [he,rootWeightedNorm_sub_comm] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left hi (by positivity [conditionalGramLoss_nonneg])).trans_eq (by ring))

lemma conditionalGram_inverse_pair_error {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (u v : RootHilbert n) :
    |⟪u,(conditionalGramEquiv j U θ hθ hreg hθupper).symm v-
      WithLp.toLp 2 (rootFilter U (realInverseCoefficient j) v)⟫_ℝ|≤
      (conditionalGramLoss*θ*(686*inverseBudget))*‖u‖*‖v‖ := by
  have h := conditionalGram_inverse_error j U θ hθ hreg hθupper 0 le_rfl
    (by positivity [factorDecayRate_pos]) filterRate_pos.le 0 v
  simp only [rootWeightedNorm_zero,WithLp.toLp_ofLp] at h
  have he : WithLp.toLp 2 ((conditionalGramEquiv j U θ hθ hreg hθupper).symm v-
      rootFilter U (realInverseCoefficient j) v)=
      (conditionalGramEquiv j U θ hθ hreg hθupper).symm v-
        WithLp.toLp 2 (rootFilter U (realInverseCoefficient j) v) := rfl
  rw [he] at h
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg u)).trans_eq (by ring))
end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference
lemma integerAdjointFilter_counting {n : ℕ} (U : Link 4 n → SU2)
    (a : (Fin 4 → ℤ) → ℝ) (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (integerAdjointFilter U a f)≤(∑'k,|a k|)*countingNorm f := by
  have h := weightedNorm_tsum_le (n:=n) 0 0
    (fun k=>a k • word U (reverseWord (coordinateWord k)) f)
    (summable_word_series U a ha (fun k=>reverseWord (coordinateWord k)) f)
  simp only [weightedNorm_zero,countingNorm_smul,countingNorm_word] at h
  rwa [tsum_mul_right] at h

lemma wilson_integerAdjointFilter_counting {n : ℕ} (U : Link 4 n → SU2)
    (j : ℕ) (μ ν : Fin 4) (b : Bool) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (integerAdjointFilter U (realCoefficient j μ ν b) f)≤coefficientBudget*countingNorm f := by
  have h := integerAdjointFilter_counting U _ (summable_realCoefficient_abs j μ ν b) f
  have hb := wilson_coefficientMoment_le j μ ν b 0 (by positivity [factorDecayRate_pos]) 0
  simp only [coefficientMoment,momentTerm,zero_mul,Real.exp_zero,pow_zero,mul_one,
    Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at hb
  exact h.trans (mul_le_mul_of_nonneg_right hb (countingNorm_nonneg f))
end Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurlGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators WilsonCurlPrincipal

def curvatureOperatorBudget : ℝ :=wilsonReserve+coefficientBudget^2
lemma curvatureOperatorBudget_pos : 0<curvatureOperatorBudget := by
  unfold curvatureOperatorBudget
  positivity [wilsonReserve_pos]

lemma positiveCurvature_counting {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (f : ChannelField (Plane 4) n) :
    channelNorm 0 0 (positiveCurvature j U f)≤curvatureOperatorBudget*channelNorm 0 0 f := by
  simp only [channelNorm,weightedNorm_zero,mul_sum]
  apply sum_le_sum
  intro p _
  have h1 := integerFilter_weighted U (realCoefficient j p.1.1 p.1.2 false)
    (summable_realCoefficient_abs j p.1.1 p.1.2 false) 0 le_rfl
    (summable_wilson_moment j p.1.1 p.1.2 false 0 (by positivity [factorDecayRate_pos]) 0) 0 (f p)
  have hB := wilson_coefficientMoment_le j p.1.1 p.1.2 false 0 (by positivity [factorDecayRate_pos]) 0
  simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,one_mul] at hB
  simp only [weightedNorm_zero] at h1
  have h2 := wilson_integerAdjointFilter_counting U j p.1.1 p.1.2 false
    (integerFilter U (realCoefficient j p.1.1 p.1.2 false) (f p))
  have h12 := h2.trans (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right hB (countingNorm_nonneg _))) coefficientBudget_pos.le)
  have ht := countingNorm_add_le (wilsonReserve • f p)
    (integerAdjointFilter U (realCoefficient j p.1.1 p.1.2 false)
      (integerFilter U (realCoefficient j p.1.1 p.1.2 false) (f p)))
  rw [countingNorm_smul,abs_of_pos wilsonReserve_pos] at ht
  exact (ht.trans (add_le_add (le_refl _) h12)).trans_eq (by unfold curvatureOperatorBudget;ring)

lemma positiveFine_counting_curl {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (f : ChannelField (Fin 4) n) :
    channelNorm 0 0 (positiveFine j U f)≤8*curvatureOperatorBudget*channelNorm 0 0 (curl U f) := by
  have h := curlAdjoint_weighted U 0 le_rfl 0 (positiveCurvature j U (curl U f))
  simp only [Real.exp_zero,mul_one] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (positiveCurvature_counting j U (curl U f))
    (by norm_num))).trans_eq (by ring)
end Mettapedia.QuantumTheory.YangMills.WilsonCurlGram
namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonBlockGauge
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators WilsonConditionalInverse
open WilsonCurlGram WilsonCurlPrincipal WilsonFlatKineticComparison WilsonReferenceTangentLift

lemma curl_channelNorm_sq {n : ℕ} (U : Link 4 n → SU2) (A : Link 4 n → ℍ[ℝ]) :
    channelNorm 0 0 (curl U (fun μ x=>A (x,μ)))^2≤6*fieldEnergy U A := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p : Plane 4=>(1:ℝ))
    (fun p : Plane 4=>countingNorm (curl U (fun μ x=>A (x,μ)) p))
  simp only [one_mul,one_pow,sum_const,card_univ,show Fintype.card (Plane 4)=6 by decide,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one,countingNorm_sq] at h
  have he : (∑p : Plane 4,WilsonCovariantEnergy.energy (curl U (fun μ x=>A (x,μ)) p))=fieldEnergy U A := by
    simp only [WilsonCovariantEnergy.energy,fieldEnergy,Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro p _
    rw [curl_eq_fieldCurl]
  rw [he] at h
  simpa only [channelNorm,weightedNorm_zero] using h

/-- The actual positive-reference source after removing the soft mismatch by the exact lift. -/
def curvatureSource {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (A : Link 4 n → ℍ[ℝ]) : RootHilbert n :=
  WithLp.toLp 2 (fun i=>positiveFine j (referenceLift U)
    (fun μ x=>referenceJet A (x,μ)) (freeEdge n i).2 (freeEdge n i).1)

lemma curvatureSource_norm_sq {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (A : Link 4 n → ℍ[ℝ]) :
    ‖curvatureSource j U A‖^2≤1536*curvatureOperatorBudget^2*fieldEnergy U A := by
  let f : ChannelField (Fin 4) (doubleIndex n) := fun μ x=>referenceJet A (x,μ)
  let g : Link 4 (doubleIndex n) → ℍ[ℝ] := fun e=>positiveFine j (referenceLift U) f e.2 e.1
  have hr := restrict_weightedNorm 0 le_rfl (0 : Site 4 n) g
  simp only [zero_div,Real.exp_zero,one_mul,rootWeightedNorm_zero] at hr
  have hl := linkWeightedNorm_le_channelNorm 0 (doubleSite (0 : Site 4 n)) g
  have he (ηo : Site 4 (doubleIndex n)) :
      channelNorm 0 ηo (fun μ x=>g (x,μ))=channelNorm 0 0 (positiveFine j (referenceLift U) f) := by
    simp only [channelNorm,weightedNorm_zero];rfl
  rw [he] at hl
  have hc := positiveFine_counting_curl j (referenceLift U) f
  have hh : ‖curvatureSource j U A‖≤8*curvatureOperatorBudget*channelNorm 0 0 (curl (referenceLift U) f) :=
    hr.trans (hl.trans hc)
  have hcurl := curl_channelNorm_sq (referenceLift U) (referenceJet A)
  rw [fieldEnergy_referenceJet] at hcurl
  have hnon : 0≤channelNorm 0 (0 : Site 4 (doubleIndex n)) (curl (referenceLift U) f) :=
    sum_nonneg (fun _ _=>weightedNorm_nonneg _ _ _)
  calc
    _≤(8*curvatureOperatorBudget*channelNorm 0 0 (curl (referenceLift U) f))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    _=(8*curvatureOperatorBudget)^2*channelNorm 0 0 (curl (referenceLift U) f)^2 := by ring
    _≤(8*curvatureOperatorBudget)^2*(6*(4*fieldEnergy U A)) :=
      mul_le_mul_of_nonneg_left hcurl (sq_nonneg _)
    _=_ := by ring

lemma curvatureSource_eq_zero {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → ℍ[ℝ]) (hA : fieldEnergy U A=0) : curvatureSource j U A=0 := by
  have h := curvatureSource_norm_sq j U A
  rw [hA,mul_zero] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (curvatureSource j U A)])

lemma curvatureSource_inverse_error {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → ℍ[ℝ]) :
    |⟪curvatureSource j U A,
      (conditionalGramEquiv j U θ hθ hreg hθupper).symm (curvatureSource j U A)-
        WithLp.toLp 2 (rootFilter U (realInverseCoefficient j) (curvatureSource j U A))⟫_ℝ|≤
      (conditionalGramLoss*(686*inverseBudget)*1536*curvatureOperatorBudget^2)*θ*fieldEnergy U A := by
  have h := conditionalGram_inverse_pair_error j U θ hθ hreg hθupper
    (curvatureSource j U A) (curvatureSource j U A)
  have hc := curvatureSource_norm_sq j U A
  have hb := mul_le_mul_of_nonneg_left hc
    (show 0≤conditionalGramLoss*θ*(686*inverseBudget) by positivity [conditionalGramLoss_nonneg,inverseBudget_pos])
  exact h.trans ((by convert hb using 1 <;> ring):_)
end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
