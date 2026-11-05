/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalInverse

/-!
# An exact inverse of the covariant conditional principal

The full integer inverse coefficients give an approximate inverse with
curvature-sized error. Finite dimensionality upgrades injectivity to an
actual inverse. On the explicit positive window the weighted inverse
bound is `686*inverseBudget`; the approximation error retains both source
norms. These are principal-operator statements, not nonlinear Hessian or
unconditioned covariance estimates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalInverse
open StrongCouplingCrossing SU2WilsonBlockPilot WilsonKineticWindingOperators
open SU2WilsonAveragedFourier SU2WilsonAveragedRooted SU2WilsonAveragedAlias SU2WilsonAveragedConditionalLocality
open WilsonCovariantCommutator WilsonCovariantFourierProduct

def integerFilterL {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) :
    WilsonCovariantEnergy.Field n →ₗ[ℝ] WilsonCovariantEnergy.Field n where
  toFun := integerFilter U a
  map_add' f g := by
    simp only [integerFilter,word_add,smul_add]
    exact (summable_word_series U a ha coordinateWord f).tsum_add
      (summable_word_series U a ha coordinateWord g)
  map_smul' r f := by
    simp only [integerFilter,word_smul,smul_comm (a _) r]
    exact tsum_const_smul'' r

lemma rootFilter_add {n : ℕ} (U : Link 4 n→SU2)
    (a : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|))
    (f g : RootIndex n→ℍ[ℝ]) : rootFilter U a (f+g)=rootFilter U a f+rootFilter U a g := by
  apply (rootChannelEquiv n).injective
  simp only [rootFilter,map_add,LinearEquiv.apply_symm_apply]
  funext i
  change (∑j,integerFilter U (a i j) ((rootChannelEquiv n f+rootChannelEquiv n g) j))=_
  simp only [matrixFilter,Pi.add_apply,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  exact (integerFilterL U (a i j) (ha i j)).map_add _ _

lemma rootFilter_smul {n : ℕ} (U : Link 4 n→SU2)
    (a : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|))
    (r : ℝ) (f : RootIndex n→ℍ[ℝ]) : rootFilter U a (r • f)=r • rootFilter U a f := by
  apply (rootChannelEquiv n).injective
  simp only [rootFilter,map_smul,LinearEquiv.apply_symm_apply]
  funext i
  change (∑j,integerFilter U (a i j) (r • (rootChannelEquiv n f) j))=_
  have he (j : FreeCell) : integerFilter U (a i j) (r • (rootChannelEquiv n f) j)=
      r • integerFilter U (a i j) ((rootChannelEquiv n f) j) :=
    (integerFilterL U (a i j) (ha i j)).map_smul r _
  simp_rw [he]
  simp only [matrixFilter,Pi.smul_apply,smul_sum]

def rootFilterL {n : ℕ} (U : Link 4 n→SU2)
    (a : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) :
    (RootIndex n→ℍ[ℝ]) →ₗ[ℝ] (RootIndex n→ℍ[ℝ]) where
  toFun := rootFilter U a
  map_add' := rootFilter_add U a ha
  map_smul' := rootFilter_smul U a ha

lemma rootWeightedNorm_sub_le {n : ℕ} (η : ℝ) (o : Site 4 n) (f g : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o (f-g)≤rootWeightedNorm η o f+rootWeightedNorm η o g := by
  unfold rootWeightedNorm
  have he : WithLp.toLp 2 (fun i=>Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • (f-g) i)=
      WithLp.toLp 2 (fun i=>Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • f i)-
      WithLp.toLp 2 (fun i=>Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • g i) := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • (f i-g i)=_
    exact smul_sub _ _ _
  rw [he]
  exact norm_sub_le _ _

lemma inverseFilter_weighted {n : ℕ} (U : Link 4 n→SU2) (j : ℕ)
    (η : ℝ) (hη : 0≤η) (hηu : η≤filterRate) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o (rootFilter U (realInverseCoefficient j) f)≤
      343*inverseBudget*rootWeightedNorm η o f := by
  apply rootFilter_weighted U _ (summable_realInverse_abs j) η hη
    (fun e g=>summable_inverse_moment j e g η (hηu.trans filterRate_le.2) 0)
    inverseBudget inverseBudget_pos.le
  intro e g
  change coefficientMoment (fun k=>(inverseCoefficient j e g k).re) η 0≤ inverseBudget
  simpa only [realInverseCoefficient,Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,one_mul] using
    inverse_coefficientMoment_le j e g η (hηu.trans filterRate_le.2) 0

lemma conditional_filter_coercivity {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ)
    (η : ℝ) (hη : 0≤η) (hηu : η≤filterRate) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    (1-inverseProductConstant*θ)*rootWeightedNorm η o f≤
      343*inverseBudget*rootWeightedNorm η o (rootFilter U (realSymbolCoefficient j) f) := by
  have he := conditional_rootFilter_inverse_error U θ hθ hreg j η hη hηu o f
  have hb := inverseFilter_weighted U j η hη hηu o (rootFilter U (realSymbolCoefficient j) f)
  have ht := rootWeightedNorm_sub_le η o
    (rootFilter U (realInverseCoefficient j) (rootFilter U (realSymbolCoefficient j) f))
    (rootFilter U (realInverseCoefficient j) (rootFilter U (realSymbolCoefficient j) f)-f)
  rw [show rootFilter U (realInverseCoefficient j) (rootFilter U (realSymbolCoefficient j) f)-
    (rootFilter U (realInverseCoefficient j) (rootFilter U (realSymbolCoefficient j) f)-f)=f by abel] at ht
  nlinarith only [he,hb,ht]

lemma rootWeightedNorm_eq_zero_iff {n : ℕ} (η : ℝ) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o f=0 ↔ f=0 := by
  constructor
  · intro h
    have he := norm_eq_zero.mp h
    have hz := congrArg (WithLp.equiv 2 (RootIndex n→ℍ[ℝ])) he
    funext i
    have hi := congrFun hz i
    change Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • f i=0 at hi
    exact (smul_eq_zero.mp hi).resolve_left (Real.exp_ne_zero _)
  · rintro rfl
    simp [rootWeightedNorm]
    rfl

def conditionalFilterL {n : ℕ} (U : Link 4 n→SU2) (j : ℕ) :
    (RootIndex n→ℍ[ℝ]) →ₗ[ℝ] (RootIndex n→ℍ[ℝ]) :=
  rootFilterL U (realSymbolCoefficient j) (summable_realSymbol_abs j)

lemma conditionalFilter_injective {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : inverseProductConstant*θ<1) (j : ℕ) :
    Function.Injective (conditionalFilterL U j) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hb := conditional_filter_coercivity U θ hθ hreg j 0 le_rfl filterRate_pos.le 0 f
  change rootFilter U (realSymbolCoefficient j) f=0 at hf
  rw [hf,(rootWeightedNorm_eq_zero_iff 0 0 0).mpr rfl,mul_zero] at hb
  have hz : rootWeightedNorm 0 (0 : Site 4 n) f=0 := by
    nlinarith [rootWeightedNorm_nonneg 0 (0 : Site 4 n) f]
  exact (rootWeightedNorm_eq_zero_iff 0 0 f).mp hz

lemma conditionalFilter_bijective {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : inverseProductConstant*θ<1) (j : ℕ) :
    Function.Bijective (conditionalFilterL U j) := by
  have hi := conditionalFilter_injective U θ hθ hreg hsmall j
  exact ⟨hi,(LinearMap.injective_iff_surjective).mp hi⟩

def conditionalFilterEquiv {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : inverseProductConstant*θ<1) (j : ℕ) :
    (RootIndex n→ℍ[ℝ]) ≃ₗ[ℝ] (RootIndex n→ℍ[ℝ]) :=
  LinearEquiv.ofBijective (conditionalFilterL U j) (conditionalFilter_bijective U θ hθ hreg hsmall j)

lemma conditionalFilter_inverse_weighted {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : inverseProductConstant*θ<1) (j : ℕ)
    (η : ℝ) (hη : 0≤η) (hηu : η≤filterRate) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o ((conditionalFilterEquiv U θ hθ hreg hsmall j).symm f)≤
      (343*inverseBudget/(1-inverseProductConstant*θ))*rootWeightedNorm η o f := by
  have hh := conditional_filter_coercivity U θ hθ hreg j η hη hηu o
    ((conditionalFilterEquiv U θ hθ hreg hsmall j).symm f)
  have he : rootFilter U (realSymbolCoefficient j)
      ((conditionalFilterEquiv U θ hθ hreg hsmall j).symm f)=f :=
    (conditionalFilterEquiv U θ hθ hreg hsmall j).apply_symm_apply f
  rw [he] at hh
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hsmall)).mpr (by nlinarith only [hh])

lemma inverseProductConstant_nonneg : 0≤ inverseProductConstant := by
  unfold inverseProductConstant forwardFirstMoment inverseFirstMoment
  exact mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg symbolBudget_nonneg (by linarith [precisionRowRate_pos])))
    (div_nonneg inverseBudget_pos.le (by linarith [conditionalInverseRate_pos]))

lemma rootWeightedNorm_sub_comm {n : ℕ} (η : ℝ) (o : Site 4 n) (f g : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o (f-g)=rootWeightedNorm η o (g-f) := by
  unfold rootWeightedNorm
  have he : WithLp.toLp 2 (fun i=>Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • (f-g) i)=
      -(WithLp.toLp 2 (fun i=>Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • (g-f) i)) := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • (f i-g i)=
      -(Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • (g i-f i))
    rw [←smul_neg,neg_sub]
  rw [he,norm_neg]

lemma conditionalFilter_inverse_error {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : inverseProductConstant*θ<1) (j : ℕ)
    (η : ℝ) (hη : 0≤η) (hηu : η≤filterRate) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o ((conditionalFilterEquiv U θ hθ hreg hsmall j).symm f-
      rootFilter U (realInverseCoefficient j) f)≤
      (inverseProductConstant*θ)*(343*inverseBudget/(1-inverseProductConstant*θ))*
        rootWeightedNorm η o f := by
  have hh := conditional_rootFilter_inverse_error U θ hθ hreg j η hη hηu o
    ((conditionalFilterEquiv U θ hθ hreg hsmall j).symm f)
  have he : rootFilter U (realSymbolCoefficient j)
      ((conditionalFilterEquiv U θ hθ hreg hsmall j).symm f)=f :=
    (conditionalFilterEquiv U θ hθ hreg hsmall j).apply_symm_apply f
  rw [he,rootWeightedNorm_sub_comm] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (conditionalFilter_inverse_weighted U θ hθ hreg hsmall j η hη hηu o f)
    (mul_nonneg inverseProductConstant_nonneg hθ)).trans_eq (by ring))

def inverseCurvatureWindow : ℝ := 1/(2*(1+inverseProductConstant))

lemma inverseCurvatureWindow_pos : 0 < inverseCurvatureWindow := by
  unfold inverseCurvatureWindow
  positivity [inverseProductConstant_nonneg]

lemma inverseCurvatureWindow_error {θ : ℝ} (hθ : θ≤ inverseCurvatureWindow) :
    inverseProductConstant*θ≤1/2 := by
  have hc := inverseProductConstant_nonneg
  have hd : 0<2*(1+inverseProductConstant) := by positivity
  have hb := mul_le_mul_of_nonneg_left hθ hc
  have hh : inverseProductConstant*inverseCurvatureWindow≤1/2 := by
    unfold inverseCurvatureWindow
    rw [mul_one_div]
    apply (div_le_iff₀ hd).mpr
    linarith
  exact hb.trans hh

lemma conditionalFilter_inverse_half_bound {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hwindow : θ≤ inverseCurvatureWindow) (j : ℕ)
    (η : ℝ) (hη : 0≤η) (hηu : η≤filterRate) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    ∃g : RootIndex n→ℍ[ℝ], rootFilter U (realSymbolCoefficient j) g=f ∧
      rootWeightedNorm η o g≤686*inverseBudget*rootWeightedNorm η o f := by
  have he := inverseCurvatureWindow_error hwindow
  have hs : inverseProductConstant*θ<1 := by linarith
  let g := (conditionalFilterEquiv U θ hθ hreg hs j).symm f
  refine ⟨g,(conditionalFilterEquiv U θ hθ hreg hs j).apply_symm_apply f,?_⟩
  have hb := conditionalFilter_inverse_weighted U θ hθ hreg hs j η hη hηu o f
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (rootWeightedNorm_nonneg η o f)
  apply (div_le_iff₀ (sub_pos.mpr hs)).mpr
  nlinarith [inverseBudget_pos]

lemma rootWeightedNorm_zero {n : ℕ} (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm 0 o f=‖WithLp.toLp 2 f‖ := by
  simp only [rootWeightedNorm,zero_mul,Real.exp_zero,one_smul]

lemma conditionalFilter_inverse_pair_error {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : inverseProductConstant*θ<1) (j : ℕ)
    (u v : RootIndex n→ℍ[ℝ]) :
    |⟪WithLp.toLp 2 u,WithLp.toLp 2
      ((conditionalFilterEquiv U θ hθ hreg hsmall j).symm v-
        rootFilter U (realInverseCoefficient j) v)⟫_ℝ|≤
      (inverseProductConstant*θ)*(343*inverseBudget/(1-inverseProductConstant*θ))*
        ‖WithLp.toLp 2 u‖*‖WithLp.toLp 2 v‖ := by
  have hh := conditionalFilter_inverse_error U θ hθ hreg hsmall j 0 le_rfl filterRate_pos.le 0 v
  simp only [rootWeightedNorm_zero] at hh
  apply (abs_real_inner_le_norm _ _).trans
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)
end Mettapedia.QuantumTheory.YangMills.WilsonConditionalInverse
