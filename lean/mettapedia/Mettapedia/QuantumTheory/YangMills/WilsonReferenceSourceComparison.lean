/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianNonlinearSources
import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality
import Mathlib.Analysis.Matrix.Order

/-!
# Nonlinear weights on the three-color Wilson Gaussian reference

At relative kernel strength four, the complete generated conditional
precision and selected positive-reference
source rows have a common spatial response-column bound, fixed before
volume, prior Gaussian depth and the selected plaquettes. Tensoring with the
three Lie colors keeps that column bound and gives exactly nine source rows
per plaquette. The real Gaussian density has its usual one-half quadratic
normalization.

A bounded nonlinear weight with coordinatewise Lipschitz budget
`epsilon * sqrt beta` has a normalized source comparison with no volume
factor. Its source-row error is `noisePrice (1-t) (sqrt t * epsilon * C)`;
it vanishes when the response budget vanishes. Every retained mean remains
in the explicit source minimum and displacement term. The global bound on
the remainder is used only to justify the integrals.

A fixed source-space inverse bounds the displaced center by the L1 size
of its selected source offsets. With theta=p/sqrt(beta), p>=128, remainder
Lipschitz scale R/theta and offsets at most M*theta, an explicit entropy
constant depends on R and M before p, beta, volume, depth and source data.
One local bounded completion can be chosen before all selected source sets,
source parameters and means. Its actual infimum shift is retained.

These are Gaussian completions with nonlinear weights, using the indicated
identity-background precision. The estimates do not identify this weight
with a generated Wilson Haar density. Its response dictionary, full matched
flat-background kinetic data, chart and sourced bad-region normalizers
remain additional application obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder Matrix Topology Kronecker
namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceSourceComparison
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources
open Mettapedia.ProbabilityTheory.GaussianQuadraticSourceLocality
open Mettapedia.ProbabilityTheory.GaussianNonlinearSources
open Mettapedia.ProbabilityTheory.LocalizedResolvent
open Mettapedia.QuantumTheory.YangMills
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedRooted
open SU2WilsonAveragedResolvent SU2WilsonAveragedSchur SU2WilsonAveragedStiffness SU2WilsonAveragedConditionalLocality
open WilsonGaussianSources WilsonGaussianSourceLocality

section Colors
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

def colors (A : Matrix ι κ ℂ) : Matrix (ι×Fin 3) (κ×Fin 3) ℂ:=A ⊗ₖ 1

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma colors_apply (A : Matrix ι κ ℂ) (i : ι) (j : κ) (a b : Fin 3) :
    colors A (i,a) (j,b)=if a=b then A i j else 0 := by
  simp [colors,Matrix.one_apply]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
private lemma colors_mul (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) : colors A*colors B=colors (A*B) := by
  simp only [colors,←Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [Fintype ι] in
private lemma colors_one : colors (1 : Matrix ι ι ℂ)=1 :=Matrix.one_kronecker_one

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma colors_star (A : Matrix ι κ ℂ) : (colors A).conjTranspose=colors A.conjTranspose := by
  simp only [colors,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

private lemma colors_inv (H : Matrix ι ι ℂ) (hH : H.PosDef) : (colors H)⁻¹=colors H⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [colors_mul,Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),colors_one]

omit [DecidableEq ι] in
private lemma colors_posDef (H : Matrix ι ι ℂ) (hH : H.PosDef) : (colors H).PosDef :=
  hH.kronecker Matrix.PosDef.one

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma colors_real (A : Matrix ι κ ℂ) (hA : ∀i j,(A i j).im=0) :
    ∀i j,(colors A i j).im=0 := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [colors_apply]
  split_ifs <;> simp [hA]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private lemma colors_mulVec (A : Matrix ι κ ℂ) (v : κ×Fin 3→ℂ) (i : ι) (a : Fin 3) :
    (colors A*ᵥv) (i,a)=(A*ᵥ(fun j=>v (j,a))) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,colors_apply,ite_mul]

omit [DecidableEq ι] in
private lemma colors_quadratic (H : Matrix ι ι ℂ) (v : ι×Fin 3→ℂ) :
    quadratic (colors H) v=∑a : Fin 3,quadratic H (fun i=>v (i,a)) := by
  unfold quadratic dotProduct
  simp only [Fintype.sum_prod_type,Pi.star_apply,colors_mulVec,Complex.re_sum]
  rw [sum_comm]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma colors_domination (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v) (v : ι×Fin 3→ℂ) :
    (∑i,‖(colors C*ᵥv) i‖^2)≤quadratic (colors H) v := by
  rw [colors_quadratic,Fintype.sum_prod_type]
  simp_rw [colors_mulVec]
  rw [sum_comm]
  exact sum_le_sum (fun a _=>hC (fun i=>v (i,a)))

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma colors_column_sum (A : Matrix ι κ ℂ) (j : κ) (a : Fin 3) :
    (∑i,‖colors A i (j,a)‖)=∑i,‖A i j‖ := by
  simp [Fintype.sum_prod_type,colors_apply,apply_ite]

end Colors

def responseBudget : ℝ:=sourceRowBudget frozenSpatialRate*inverseRowBudget

lemma responseBudget_nonneg : 0≤responseBudget :=
  mul_nonneg (sourceRowBudget_nonneg _) inverseRowBudget_nonneg

/-- The response to one selected row is exponentially summable at the fixed
spatial rate, before every volume and prior Gaussian elimination depth. -/
theorem response_weighted_column (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (r : T×Fin 3) :
    (∑i,Real.exp (frozenSpatialRate*dist (projectLink n 1 (r.1.1.1,(0:Fin 4))) (rootOrigin n i))*
      ‖((generatedConditional n j 4 (fun _ _=>1))⁻¹*(rootSource j T).conjTranspose) i r‖)≤responseBudget := by
  let H:=generatedConditional n j 4 (fun _ _=>1)
  have hH : H.IsHermitian:=
    (generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)).isHermitian
  have hI : ∀i,(∑k,Real.exp (frozenSpatialRate*dist (rootOrigin n i) (rootOrigin n k))*‖H⁻¹ i k‖) ≤ inverseRowBudget := by
    let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
    exact weightedRows_mono_rate _ frozenSpatialRate_le_inverse
      (generatedConditional_identity_inverse_weighted_row n j)
  have h:=rectangular_weighted_mul
    (fun r : T×Fin 3=>projectLink n 1 (r.1.1.1,(0:Fin 4))) (rootOrigin n) (rootOrigin n)
    (rootSource j T) H⁻¹ frozenSpatialRate_pos.le inverseRowBudget_nonneg
    (rootSource_weighted_row n j T frozenSpatialRate_pos.le frozenSpatialRate_le_factor) hI r
  have he : (H⁻¹*(rootSource j T).conjTranspose).conjTranspose=rootSource j T*H⁻¹ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hH.inv.eq]
  simpa only [←he,Matrix.conjTranspose_apply,norm_star,responseBudget,H] using h

lemma response_column (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (r : T×Fin 3) :
    (∑i,‖((generatedConditional n j 4 (fun _ _=>1))⁻¹*(rootSource j T).conjTranspose) i r‖)≤responseBudget := by
  apply le_trans _ (response_weighted_column n j T r)
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg frozenSpatialRate_pos.le dist_nonneg))

abbrev Noise (n : ℕ):=RootIndex n×Fin 3
abbrev Source (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))):=(T×Fin 3)×Fin 3

def precision (n j : ℕ) : Matrix (Noise n) (Noise n) ℂ:=
  colors (generatedConditional n j 4 (fun _ _=>1))

def sourceRows {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Matrix (Source n T) (Noise n) ℂ:=colors (rootSource j T)

lemma precision_posDef (n j : ℕ) : (precision n j).PosDef :=
  colors_posDef _ (generatedConditional_posDef (by norm_num : (0:ℝ)<4)
    n j (fun _ _=>1) (by intros;simp))

lemma precision_real (n j : ℕ) : ∀i k,(precision n j i k).im=0 :=
  colors_real _ (generatedConditional_identity_real n j)

lemma sourceRows_real (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∀i k,(sourceRows j T i k).im=0 :=colors_real _ (rootSource_real j T)

lemma sourceRows_domination (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (v : Noise n→ℂ) : (∑i,‖(sourceRows j T*ᵥv) i‖^2)≤quadratic (precision n j) v :=
  colors_domination _ _ (rootSource_domination n j T) v

lemma colored_response (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (precision n j)⁻¹*(sourceRows j T).conjTranspose=
      colors ((generatedConditional n j 4 (fun _ _=>1))⁻¹*(rootSource j T).conjTranspose) := by
  unfold precision sourceRows
  rw [colors_inv _ (generatedConditional_posDef (by norm_num : (0:ℝ)<4)
    n j (fun _ _=>1) (by intros;simp)),colors_star,colors_mul]

private lemma scaled_response {n : ℕ} {T : Finset (Plaquette 4 (doubleIndex n))} (H : Matrix (Noise n) (Noise n) ℂ)
    (C : Matrix (Source n T) (Noise n) ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β) :
    (β • H)⁻¹*(Real.sqrt β • C).conjTranspose=
      (Real.sqrt β/β) • (H⁻¹*C.conjTranspose) := by
  rw [inverse_real_smul H hH hβ,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

lemma scaled_response_column (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β ε : ℝ} (hβ : 0<β) (hε : 0≤ε) (r : Source n T) :
    (∑i,(ε*Real.sqrt β)*|(((β • precision n j)⁻¹*
      (Real.sqrt β • sourceRows j T).conjTranspose) i r).re|)≤ε*responseBudget := by
  rw [scaled_response _ _ (precision_posDef n j) hβ]
  have hb : (∑i,‖((precision n j)⁻¹*(sourceRows j T).conjTranspose) i r‖)≤responseBudget := by
    rw [colored_response]
    exact (colors_column_sum _ r.1 r.2).trans_le (response_column n j T r.1)
  calc
    _≤(ε*Real.sqrt β)*(Real.sqrt β/β)*
        (∑i,‖((precision n j)⁻¹*(sourceRows j T).conjTranspose) i r‖) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simp only [Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hβ.le)]
      have h:=mul_le_mul_of_nonneg_left
        (Complex.abs_re_le_norm (((precision n j)⁻¹*(sourceRows j T).conjTranspose) i r))
        (by positivity : 0≤(ε*Real.sqrt β)*(Real.sqrt β/β))
      nlinarith only [h]
    _=ε*(∑i,‖((precision n j)⁻¹*(sourceRows j T).conjTranspose) i r‖) := by
      have hc : (ε*Real.sqrt β)*(Real.sqrt β/β)=ε := by
        field_simp [hβ.ne'];rw [Real.sq_sqrt hβ.le]
      rw [hc]
    _≤_:=mul_le_mul_of_nonneg_left hb hε

private lemma shiftedCenter_scaled (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t : ℝ} (hβ : 0<β) (hT : (tiltedPrecision (precision n j) (sourceRows j T) t).PosDef)
    (m : Noise n→ℂ) :
    shiftedCenter (β • precision n j) (Real.sqrt β • sourceRows j T) t m=
      shiftedCenter (precision n j) (sourceRows j T) t m := by
  unfold shiftedCenter
  rw [tiltedPrecision_scaled _ _ _ hβ.le,sourceVector_scaled _ hβ.le,
    inverse_real_smul _ hT hβ,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,
    inv_mul_cancel₀ hβ.ne',one_smul]

def sourceEnergy3 (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (m z : Noise n→ℝ) : ℝ:=sourceEnergy (sourceRows j T) (realEmbed m) (realEmbed z)

def sourceCenter (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ)
    (m : Noise n→ℝ) : Noise n→ℝ:=fun i=>
      (shiftedCenter (precision n j) (sourceRows j T) t (realEmbed m) i).re

def sourceMinimumShift (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ)
    (m : Noise n→ℝ) : ℝ:=minimumShift (precision n j) (sourceRows j T) t (realEmbed m)

def entropyRatio (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β t : ℝ) : ℝ:=
  realPartition (tiltedPrecision (β • precision n j) (Real.sqrt β • sourceRows j T) t)/
    realPartition (β • precision n j)

/-- Exact nonlinear comparison with the Gaussian minimum, determinant and
retained-mean displacement all explicit. The bound contains no volume or
prior-depth factor. -/
theorem completion_source_comparison (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t ε : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (hε : 0≤ε)
    (m : Noise n→ℝ) (R : (Noise n→ℝ)→ℝ) (hR : Measurable R)
    {K : ℝ} (hRb : ∀x,|R x|≤K)
    (hlip : ∀x y,|R x-R y|≤(ε*Real.sqrt β)*(∑i,|x i-y i|)) :
    |Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T m z)
      ∂(realLaw (β • precision n j)).tilted (fun z=>-R z))-
      β*sourceMinimumShift n j T t m-Real.log (entropyRatio n j T β t)|≤
      (ε*Real.sqrt β)*(∑i,|sourceCenter n j T t m i|)+
      (9*(T.card:ℝ))*noisePrice (1-t) (Real.sqrt t*(ε*responseBudget)) := by
  have hP:=precision_posDef n j
  have hC:=sourceRows_domination n j T
  have hT:=tiltedPrecision_posDef _ _ hP hC ht ht1
  have h:=log_nonlinear_real_source_of_lipschitz (β • precision n j)
    (Real.sqrt β • sourceRows j T) (hP.smul hβ)
    (real_entries_real_smul _ (precision_real n j) β)
    (real_entries_real_smul _ (sourceRows_real n j T) (Real.sqrt β))
    (scaled_domination _ _ hC hβ.le) ht ht1 m R hR hRb
    (fun _=>ε*Real.sqrt β) (by intro i;positivity) (by
      intro x y
      simpa only [Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance,
        Real.norm_eq_abs,mul_sum] using hlip x y)
    (scaled_response_column n j T hβ hε)
  have hcard : (Fintype.card (Source n T):ℝ)=9*(T.card:ℝ) := by
    simp only [Source,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [sourceEnergy_scaled _ hβ.le,minimumShift_scaled _ _ _ hβ _ hT,
    shiftedCenter_scaled n j T hβ hT,mul_assoc,hcard] at h
  simpa only [sourceEnergy3,sourceMinimumShift,entropyRatio,sourceCenter,←mul_sum,mul_assoc] using h

theorem entropyRatio_bounds (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) :
    0≤Real.log (entropyRatio n j T β t) ∧
      Real.log (entropyRatio n j T β t)≤-(9/2:ℝ)*(T.card:ℝ)*Real.log (1-t) := by
  have h:=log_real_partition_tilt_bounds (β • precision n j) (Real.sqrt β • sourceRows j T)
    ((precision_posDef n j).smul hβ)
    (real_entries_real_smul _ (precision_real n j) β)
    (real_entries_real_smul _ (sourceRows_real n j T) (Real.sqrt β))
    (scaled_domination _ _ (sourceRows_domination n j T) hβ.le) ht ht1
  have hcard : (Fintype.card (Source n T):ℝ)=9*(T.card:ℝ) := by
    simp only [Source,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat]
    ring
  change 0≤Real.log (entropyRatio n j T β t) ∧ _ at h
  refine ⟨h.1,?_⟩
  apply h.2.trans_eq
  rw [hcard]
  ring

/-- At zero Gaussian mean, the entropy and nonlinear source price are
uniform in inverse coupling, volume and prior Gaussian depth. -/
theorem zero_mean_completion_source_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t ε : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (hε : 0≤ε)
    (R : (Noise n→ℝ)→ℝ) (hR : Measurable R)
    {K : ℝ} (hRb : ∀x,|R x|≤K)
    (hlip : ∀x y,|R x-R y|≤(ε*Real.sqrt β)*(∑i,|x i-y i|)) :
    Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T 0 z)
      ∂(realLaw (β • precision n j)).tilted (fun z=>-R z))≤
      (9*(T.card:ℝ))*(-Real.log (1-t)/2+
        noisePrice (1-t) (Real.sqrt t*(ε*responseBudget))) := by
  have h:=completion_source_comparison n j T hβ ht ht1 hε 0 R hR hRb hlip
  have he : (realEmbed (0 : Noise n→ℝ) : Noise n→ℂ)=0 := by ext i;rfl
  have hm : sourceMinimumShift n j T t 0=0 := by
    unfold sourceMinimumShift
    rw [he]
    simp [minimumShift,sourceVector,quadratic]
  have hc : sourceCenter n j T t 0=0 := by
    ext i
    simp only [sourceCenter,shiftedCenter,sourceVector,he,Matrix.mulVec_zero,smul_zero,Pi.zero_apply,Complex.zero_re]
  rw [hm,hc] at h
  simp only [Pi.zero_apply,abs_zero,sum_const_zero,mul_zero,sub_zero,zero_add] at h
  have hu:=(abs_le.mp h).2
  have hg:=(entropyRatio_bounds n j T hβ ht ht1).2
  nlinarith only [hu,hg]


/-- The same normalized source is compared to the actual infimum shift of
its bounded nonlinear completion. The source center remains explicit. -/
theorem completion_source_entropy_at_minimum (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t ε : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (hε : 0≤ε)
    (m : Noise n→ℝ) (R : (Noise n→ℝ)→ℝ) (hR : Measurable R)
    {K : ℝ} (hRb : ∀x,|R x|≤K)
    (hlip : ∀x y,|R x-R y|≤(ε*Real.sqrt β)*(∑i,|x i-y i|)) :
    Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T m z)
      ∂(realLaw (β • precision n j)).tilted (fun z=>-R z))-
      realMinimumShift (β • precision n j) (Real.sqrt β • sourceRows j T) t m R≤
      Real.log (entropyRatio n j T β t)+
      2*(ε*Real.sqrt β)*(∑i,|sourceCenter n j T t m i|)+
      (9*(T.card:ℝ))*noisePrice (1-t) (Real.sqrt t*(ε*responseBudget)) := by
  have hP:=precision_posDef n j
  have hC:=sourceRows_domination n j T
  have hT:=tiltedPrecision_posDef _ _ hP hC ht ht1
  have h:=log_nonlinear_real_source_at_minimum (β • precision n j)
    (Real.sqrt β • sourceRows j T) (hP.smul hβ)
    (real_entries_real_smul _ (precision_real n j) β)
    (real_entries_real_smul _ (sourceRows_real n j T) (Real.sqrt β))
    (scaled_domination _ _ hC hβ.le) ht ht1 m R hR hRb
    (fun _=>ε*Real.sqrt β) (by intro i;positivity) (by
      intro x y
      simpa only [Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance,
        Real.norm_eq_abs,mul_sum] using hlip x y)
    (scaled_response_column n j T hβ hε)
  have hcard : (Fintype.card (Source n T):ℝ)=9*(T.card:ℝ) := by
    simp only [Source,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [sourceEnergy_scaled _ hβ.le,shiftedCenter_scaled n j T hβ hT,mul_assoc,hcard] at h
  simpa only [sourceEnergy3,entropyRatio,sourceCenter,←mul_sum,mul_assoc] using h


private lemma colors_sourcePrecision {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (t : ℝ) :
    sourcePrecision (colors H) (colors C) t=colors (sourcePrecision H C t) := by
  simp only [sourcePrecision,sourceCovariance,colors_inv H hH,colors_star,colors_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab : a=b
  · subst b
    simp [colors_apply,Matrix.one_apply]
  · simp [colors_apply,hab]

private lemma colors_row_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (i : ι) (a : Fin 3) :
    (∑j,‖colors A (i,a) j‖)=∑j,‖A i j‖ := by
  simp [Fintype.sum_prod_type,colors_apply,apply_ite]

def centerResponseBudget : ℝ:=responseBudget*sourcePrecisionInverseBudget

lemma centerResponseBudget_nonneg : 0≤centerResponseBudget :=
  mul_nonneg responseBudget_nonneg
    ((by norm_num : (0:ℝ)≤1).trans sourcePrecisionInverseBudget_ge_one)

attribute [local irreducible] WilsonKineticResponse.sourceRate in
/-- The exact displaced Gaussian center has a source-sized L1 budget.
The fixed inverse-source bound is used in source space, where its gap
survives even when an absolute Neumann test fails. -/
theorem sourceCenter_l1_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (htσ : t≤WilsonKineticResponse.sourceRate) (m : Noise n→ℝ) :
    (∑i,|sourceCenter n j T t m i|)≤
      t*centerResponseBudget*∑r,‖(sourceRows j T*ᵥrealEmbed m) r‖ := by
  have ht1 : t<1:=htσ.trans_lt (WilsonKineticResponse.sourceRate_le_seed.trans_lt (by norm_num))
  have hA (r : Source n T) :
      (∑i,‖((precision n j)⁻¹*(sourceRows j T).conjTranspose) i r‖)≤responseBudget := by
    rw [colored_response]
    exact (colors_column_sum _ r.1 r.2).trans_le (response_column n j T r.1)
  have hS (r : Source n T) :
      (∑s,‖(sourcePrecision (precision n j) (sourceRows j T) t)⁻¹ r s‖)≤
        sourcePrecisionInverseBudget := by
    have hH : (generatedConditional n j 4 (fun _ _=>1)).PosDef:=
      generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
    have hR:=(sourcePrecision_posDef _ _ hH (rootSource_domination n j T) ht ht1)
    rw [precision,sourceRows,colors_sourcePrecision _ _ hH,colors_inv _ hR,colors_row_sum]
    apply le_trans _ (sourcePrecision_inverse_frozen_row n j T ht htσ r.1)
    apply sum_le_sum
    intro s _
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg frozenSpatialRate_pos.le dist_nonneg))
  have hh:=shiftedCenter_l1_le (precision n j) (sourceRows j T)
    (precision_posDef n j) (sourceRows_domination n j T) ht ht1 responseBudget_nonneg hA hS (realEmbed m)
  apply le_trans _ hh
  apply sum_le_sum
  intro i _
  exact Complex.abs_re_le_norm _

theorem sourceCenter_l1_regular (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t θ M : ℝ} (ht : 0≤t) (htσ : t≤WilsonKineticResponse.sourceRate) (m : Noise n→ℝ)
    (hm : ∀r,‖(sourceRows j T*ᵥrealEmbed m) r‖≤M*θ) :
    (∑i,|sourceCenter n j T t m i|)≤9*t*centerResponseBudget*M*θ*(T.card:ℝ) := by
  have hcard : (Fintype.card (Source n T):ℝ)=9*(T.card:ℝ) := by
    simp only [Source,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hh:=mul_le_mul_of_nonneg_left (sum_le_sum (fun r (_ : r∈univ)=>hm r))
    (mul_nonneg ht centerResponseBudget_nonneg)
  simp only [sum_const,card_univ,nsmul_eq_mul,hcard] at hh
  exact (sourceCenter_l1_le n j T ht htσ m).trans (hh.trans_eq (by ring))

private lemma noisePrice_le_quadratic {δ x : ℝ} (hδ : (1:ℝ)/2≤δ) (hx : 0≤x) :
    noisePrice δ x≤3*x+x^2 := by
  have hd : 0<δ:=by linarith only [hδ]
  have hs : (1:ℝ)/2≤Real.sqrt δ := by
    have hh:=Real.sq_sqrt hd.le
    nlinarith only [hh,Real.sqrt_nonneg δ,hδ]
  unfold noisePrice
  rw [abs_of_nonneg hx]
  have h1 : 3*x/(2*Real.sqrt δ)≤3*x := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0≤6*x)]
  have h2 : x^2/(2*δ)≤x^2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hd)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hδ (sq_nonneg x)]
  exact add_le_add h1 h2

/-- A source entropy constant fixed before the thermal window parameter.
The source-center displacement cancels the inverse chart radius. -/
def regularEntropyBudget (R M : ℝ) : ℝ:=9*(1+
  3*(R*responseBudget/128)+(R*responseBudget/128)^2+
  2*WilsonKineticResponse.sourceRate*centerResponseBudget*M*R)

attribute [local irreducible] WilsonKineticResponse.sourceRate in
lemma regularEntropyBudget_nonneg {R M : ℝ} (hR : 0≤R) (hM : 0≤M) :
    0≤regularEntropyBudget R M := by
  unfold regularEntropyBudget
  positivity [responseBudget_nonneg,centerResponseBudget_nonneg,WilsonKineticResponse.sourceRate_pos]

/-- A fixed entropy price for a bounded completion with the cycle-Taylor
Lipschitz scale R/theta and a regular source offset M*theta.
The potential, Gaussian precision, inserted source and actual infimum
shift remain explicit. This is not an identification with a Haar fiber. -/
theorem regular_completion_entropy (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n))) {β p t R M : ℝ}
    (hβ : 0<β) (hp : 128≤p) (ht : 0≤t) (htσ : t≤WilsonKineticResponse.sourceRate)
    (hR : 0≤R) (hM : 0≤M) (m : Noise n→ℝ)
    (hm : ∀r,‖(sourceRows j T*ᵥrealEmbed m) r‖≤M*(p/Real.sqrt β))
    (V : (Noise n→ℝ)→ℝ) (hV : Measurable V) {K : ℝ} (hVb : ∀x,|V x|≤K)
    (hlip : ∀x y,|V x-V y|≤((R/p)*Real.sqrt β)*(∑i,|x i-y i|)) :
    Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T m z)
      ∂(realLaw (β • precision n j)).tilted (fun z=>-V z))-
      realMinimumShift (β • precision n j) (Real.sqrt β • sourceRows j T) t m V≤
      regularEntropyBudget R M*(T.card:ℝ) := by
  have hp0 : 0<p:=by linarith only [hp]
  have hsβ : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  have htH : t≤(1:ℝ)/2 := htσ.trans (WilsonKineticResponse.sourceRate_le_seed.trans (by norm_num))
  have ht1 : t<1:=lt_of_le_of_lt htH (by norm_num)
  have hε : 0≤R/p:=div_nonneg hR hp0.le
  have hh:=completion_source_entropy_at_minimum n j T hβ ht ht1 hε m V hV hVb hlip
  have hc:=sourceCenter_l1_regular n j T ht htσ m hm
  have hdisp : 2*((R/p)*Real.sqrt β)*(∑i,|sourceCenter n j T t m i|)≤
      18*WilsonKineticResponse.sourceRate*centerResponseBudget*M*R*(T.card:ℝ) := by
    calc
      _≤2*((R/p)*Real.sqrt β)*(9*t*centerResponseBudget*M*(p/Real.sqrt β)*(T.card:ℝ)):=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _=18*t*centerResponseBudget*M*R*(T.card:ℝ):=by
        field_simp [hp0.ne',hsβ.ne'];ring
      _≤_:=by
        have hmon:=mul_le_mul_of_nonneg_right htσ
          (by positivity [centerResponseBudget_nonneg] : 0≤18*centerResponseBudget*M*R*(T.card:ℝ))
        nlinarith only [hmon]
  have hsmall : Real.sqrt t*((R/p)*responseBudget)≤R*responseBudget/128 := by
    have hs : Real.sqrt t≤1:=Real.sqrt_le_one.mpr (htH.trans (by norm_num))
    have hpInv : R/p≤R/128:=div_le_div_of_nonneg_left hR (by norm_num) hp
    exact (mul_le_of_le_one_left (mul_nonneg hε responseBudget_nonneg) hs).trans
      (by simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hpInv responseBudget_nonneg)
  have hnoise : noisePrice (1-t) (Real.sqrt t*((R/p)*responseBudget))≤
      3*(R*responseBudget/128)+(R*responseBudget/128)^2 := by
    have h0 : 0≤Real.sqrt t*((R/p)*responseBudget):=by positivity [responseBudget_nonneg]
    have hn:=noisePrice_le_quadratic (δ:=1-t) (by linarith only [htH]) h0
    have hsum : 0≤R*responseBudget/128+Real.sqrt t*((R/p)*responseBudget):=by
      positivity [responseBudget_nonneg]
    have hprod:=mul_nonneg (sub_nonneg.mpr hsmall) hsum
    exact hn.trans (by nlinarith only [hsmall,h0,hprod])
  have hdet : Real.log (entropyRatio n j T β t)≤9*(T.card:ℝ) := by
    have hl : -Real.log (1-t)/2≤1 := by
      have hg:=Real.log_le_log (by norm_num : (0:ℝ)<1/2) (by linarith only [htH] : (1:ℝ)/2≤1-t)
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hg
      have h2:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith only [hg,h2]
    exact (entropyRatio_bounds n j T hβ ht ht1).2.trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0≤9*(T.card:ℝ))])
  apply hh.trans
  have hn:=mul_le_mul_of_nonneg_left hnoise (by positivity : 0≤9*(T.card:ℝ))
  unfold regularEntropyBudget
  nlinarith only [hdisp,hdet,hn]

/-- One local bounded completion is selected before the source set,
source parameter and displaced mean. Its local row budget, rather than
the number of interactions, sets the entropy constant. -/
theorem exists_regular_family_entropy {P : Type*} [Fintype P]
    (n j : ℕ) {β p R M : ℝ} (hβ : 0<β) (hp : 128≤p) (hR : 0≤R) (hM : 0≤M)
    (D : Set (Noise n→ℝ)) (hD : Convex ℝ D)
    (f : P→(Noise n→ℝ)→ℝ) (S : P→Finset (Noise n))
    (hloc : ∀q x y,(∀i∈S q,x i=y i)→f q x=f q y)
    (B : P→ℝ) (hB : ∀q,0≤B q)
    (hf : ∀q,∀x∈D,DifferentiableAt ℝ (f q) x)
    (hgrad : ∀q,∀x∈D,(p/Real.sqrt β)*‖fderiv ℝ (f q) x‖≤B q)
    (hbound : ∀q,∀x∈D,|f q x|≤B q)
    (hrow : ∀i,(∑q,if i∈S q then B q else 0)≤R) :
    ∃F : P→C(Noise n→ℝ,ℝ),
      (∀q,Set.EqOn (f q) (F q) D) ∧ (∀q x,|F q x|≤B q) ∧
      (∀q x y,(∀i∈S q,x i=y i)→F q x=F q y) ∧
      ∀(T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ),
        0≤t→t≤WilsonKineticResponse.sourceRate→∀m : Noise n→ℝ,
        (∀r,‖(sourceRows j T*ᵥrealEmbed m) r‖≤M*(p/Real.sqrt β))→
        Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T m z)
          ∂(realLaw (β • precision n j)).tilted (fun z=>-(∑q,F q z)))-
          realMinimumShift (β • precision n j) (Real.sqrt β • sourceRows j T) t m (fun z=>∑q,F q z)≤
          regularEntropyBudget R M*(T.card:ℝ) := by
  have hp0 : 0<p:=by linarith only [hp]
  have hsβ : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ
  let θ:=p/Real.sqrt β
  have hθ : 0<θ:=div_pos hp0 hsβ
  have hgrad' (q : P) (x : Noise n→ℝ) (hx : x∈D) :
      ‖fderiv ℝ (f q) x‖≤B q/θ :=
    (le_div_iff₀ hθ).mpr (by simpa only [mul_comm] using hgrad q x hx)
  have hrow' (i : Noise n) : (∑q,if i∈S q then B q/θ else 0)≤R/θ := by
    have he (q : P) : (if i∈S q then B q/θ else 0)=(if i∈S q then B q else 0)/θ := by
      split_ifs <;> simp
    simp only [he,←sum_div]
    exact div_le_div_of_nonneg_right (hrow i) hθ.le
  obtain ⟨F,hF,hFB,hFL,hBound,hLip⟩:=
    Mettapedia.Analysis.WeightedLipschitzExtension.exists_family_completion D hD f S hloc
      (fun q=>B q/θ) B (fun q=>div_nonneg (hB q) hθ.le) hB hf hgrad' hbound
      (fun _=>R/θ) hrow'
  refine ⟨F,hF,hFB,hFL,?_⟩
  intro T t ht htσ m hm
  have hlip : ∀x y,|(∑q,F q x)-(∑q,F q y)|≤((R/p)*Real.sqrt β)*(∑i,|x i-y i|) := by
    intro x y
    have he : R/θ=(R/p)*Real.sqrt β := by dsimp only [θ];field_simp
    simpa only [Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance,
      Real.norm_eq_abs,he,mul_sum] using hLip x y
  exact regular_completion_entropy n j T hβ hp ht htσ hR hM m hm
    (fun z=>∑q,F q z) (by fun_prop) hBound hlip

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceSourceComparison
