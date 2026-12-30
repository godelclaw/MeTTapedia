import Mettapedia.Analysis.RankOneDistance
import Mettapedia.QuantumTheory.YangMills.TransferTrace

/-!
# Open transfer slabs with finitely many readings

Each reading labels a positive kernel on the end sections. A uniform
cross-product estimate for each labeled kernel gives relative operator
control after summation. A Gram realization then tests the physical
gap using only the two open-slab tables. No stationary boundary density,
lower bound on individual reading probabilities or conditioning of the
Gram matrix enters the perturbation constant.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory ContinuousLinearMap Finset
open scoped RealInnerProductSpace
open Mettapedia.Analysis.RankOneDistance

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Pointwise relative kernel error implies relative operator norm error.
The kernels can have very different signs as quadratic forms. -/
theorem relative_operator_err {K S : C(X × X, ℝ)} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x y, |S (x,y) - K (x,y)| ≤ δ * K (x,y)) :
    ‖operator μ S - operator μ K‖ ≤ δ * ‖operator μ K‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  let u := (operator μ S - operator μ K) v
  have he : |⟪u,u⟫| ≤ δ * ⟪modulus μ u,operator μ K (modulus μ v)⟫ := by
    change |⟪u,operator μ S v - operator μ K v⟫| ≤ _
    rw [inner_sub_right,inner_operator_prod,inner_operator_prod,inner_operator_prod,
      ← integral_sub (integrable_matrix_element μ S u v) (integrable_matrix_element μ K u v),
      ← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_ae
      ((integrable_matrix_element μ S u v).sub (integrable_matrix_element μ K u v)).norm
      ((integrable_matrix_element μ K (modulus μ u) (modulus μ v)).const_mul δ)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (modulus_ae μ u),
      Measure.quasiMeasurePreserving_snd.ae (modulus_ae μ v)] with p hx hy
    dsimp
    rw [← sub_mul, abs_mul, abs_mul, hx, hy, ← mul_assoc δ]
    exact mul_le_mul_of_nonneg_right (h p.1 p.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at he
  change ‖u‖ ≤ _
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu]
    positivity
  apply le_of_mul_le_mul_left _ hu
  refine he.trans ?_
  have hb := (real_inner_le_norm (modulus μ u) (operator μ K (modulus μ v))).trans
    (mul_le_mul_of_nonneg_left ((operator μ K).le_opNorm _) (norm_nonneg _))
  rw [norm_modulus, norm_modulus] at hb
  exact (mul_le_mul_of_nonneg_left hb hd).trans_eq (by ring)

theorem power_l2 (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ) :
    operator μ (kernelPower μ K n) = operator μ K ^ (n + 1) := by
  induction n with
  | zero => simp [kernelPower]
  | succ n ih =>
    rw [pow_succ, ← ih]
    ext v : 1
    have he : toContinuous μ (kernelPower μ K (n+1)) v =
        toContinuous μ (kernelPower μ K n) (operator μ K v) := by
      ext x
      change ⟪sectionMap μ (kernelPower μ K (n+1)) x, v⟫ =
        ⟪sectionMap μ (kernelPower μ K n) x, operator μ K v⟫
      rw [section_succ μ K hs]
      exact symmetric_operator μ K hs _ _
    change BoundedContinuousFunction.toLp 2 μ ℝ (toContinuous μ (kernelPower μ K (n+1)) v) = _
    rw [he]
    rfl


namespace OpenSlab

/-- Left marginal of a slab with Haar measure on its right boundary. -/
def side (K : C(X × X, ℝ)) := continuousOperator μ K 1

omit [SecondCountableTopology X] in
theorem side_apply (K : C(X × X, ℝ)) (x : X) :
    side μ K x = ∫ y, K (x,y) ∂μ := by simp [side,continuousOperator_apply]

/-- Open weight of a single labeled slab. -/
def weight (K : C(X × X, ℝ)) := ∫ x, side μ K x ∂μ

theorem weight_reflect {K L : C(X × X, ℝ)} (h : ∀ x y, K (x,y) = L (y,x)) :
    weight μ K = weight μ L := by
  simp only [weight,side_apply]
  rw [integral_integral_swap (f := fun x y ↦ K (x,y)) (integrable_continuous_fun (μ.prod μ) K.continuous)]
  simp_rw [h]

/-- Columns for the matrix of the compressed transfer. -/
def column (K : C(X × X, ℝ)) : C(X, ℝ) :=
  (Real.sqrt (weight μ K))⁻¹ • side μ K

omit [SecondCountableTopology X] in
theorem column_apply (K : C(X × X, ℝ)) (x : X) :
    column μ K x = side μ K x / Real.sqrt (weight μ K) := by
  simp [column,div_eq_inv_mul]

/-- Integrating the relative cross-product error against both open
boundaries never divides by a uniform lower bound on label weights. -/
theorem product_error {K L : C(X × X, ℝ)} (h : ∀ x z, L (z,x) = K (x,z))
    (hw : 0 < weight μ K) {δ : ℝ} (hcross : ∀ x z a b,
      |K (x,b) * K (a,z) - K (x,z) * K (a,b)| ≤ δ * K (x,z) * K (a,b))
    (x z : X) :
    |column μ K x * column μ L z - K (x,z)| ≤ δ * K (x,z) := by
  have hrev : ∀ a b, L (a,b) = K (b,a) := fun a b ↦ h b a
  rw [column_apply,column_apply,weight_reflect μ hrev,div_mul_div_comm,
    ← sq, Real.sq_sqrt hw.le, div_sub' hw.ne',abs_div,abs_of_pos hw,div_le_iff₀ hw]
  have hl : side μ L z = ∫ a, K (a,z) ∂μ := by simp_rw [side_apply, h]
  rw [hl, mul_comm (weight μ K), weight, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (integrable_continuous_fun μ (by fun_prop))
      (integrable_continuous_fun μ (by fun_prop)), ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (integrable_continuous_fun μ (by fun_prop))
    (integrable_continuous_fun μ (by fun_prop))
  intro a
  dsimp only
  rw [side_apply μ K x,side_apply μ K a, ← integral_mul_const, ← integral_const_mul,
    ← integral_sub (integrable_continuous_fun μ (by fun_prop))
      (integrable_continuous_fun μ (by fun_prop)), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (integrable_continuous_fun μ (by fun_prop))
    (integrable_continuous_fun μ (by fun_prop))
  exact fun b ↦ hcross x z a b


variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear map with prescribed columns. -/
def columns (b : ι → E) : EuclideanSpace ℝ ι →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i).smulRight (b i)

theorem columns_apply (b : ι → E) (x : EuclideanSpace ℝ ι) :
    columns b x = ∑ i, x i • b i := by
  simp [columns]

theorem columns_adjoint [CompleteSpace E] (b : ι → E) (x : E) (i : ι) :
    adjoint (columns b) x i = ⟪b i,x⟫ := by
  classical
  have he := adjoint_inner_right (columns b) (EuclideanSpace.single i 1) x
  simpa [columns_apply,EuclideanSpace.inner_single_left,PiLp.single_apply] using he

/-- Coupling of the labels by reflection. -/
def permute (j : ι → ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i ↦ EuclideanSpace.proj (j i)))

omit [Fintype ι] in
theorem permute_apply (j : ι → ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    permute j x i = x (j i) := rfl

variable [CompleteSpace E]

/-- Polar compression in a realization of the measured Gram table. -/
def compression (j : ι → ι) (b : ι → E) : E →L[ℝ] E :=
  (columns b).comp ((permute j).comp (adjoint (columns b)))

theorem compression_apply (j : ι → ι) (b : ι → E) (x : E) :
    compression j b x = ∑ i, ⟪b (j i),x⟫ • b i := by
  simp only [compression,comp_apply,columns_apply,permute_apply,columns_adjoint]

theorem compression_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (j : ι → ι) {b : ι → E} {c : ι → H}
    (h : ∀ i k, ⟪b i,b k⟫ = ⟪c i,c k⟫) :
    ratio (compression j b) = ratio (compression j c) := by
  apply ratio_gram
  intro x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, columns_apply,columns_apply]
  simp only [sum_inner, inner_sum, real_inner_smul_left, inner_smul_right, h]

/-- Continuous product kernel for the compressed operator. -/
def products (j : ι → ι) (q : ι → C(X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p ↦ ∑ i, q i p.1 * q (j i) p.2, by fun_prop⟩

omit [SecondCountableTopology X] in
theorem products_operator (j : ι → ι) (q : ι → C(X, ℝ)) :
    operator μ (products j q) =
      compression j (fun i ↦ ContinuousMap.toLp 2 μ ℝ (q i)) := by
  ext v : 1
  rw [compression_apply]
  have hid (i : ι) : ⟪ContinuousMap.toLp 2 μ ℝ (q i),v⟫ =
      ∫ y, q i y * v y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (q i)] with y hy
    change v y * (ContinuousMap.toLp 2 μ ℝ (q i)) y = _
    rw [hy, mul_comm]
  simp_rw [hid, ← map_smul, ← map_sum]
  apply Lp.ext
  refine (operator_apply_ae μ (products j q) v).trans ?_
  refine Filter.EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ _).symm
  apply ae_of_all
  intro x
  simp only [products,ContinuousMap.coe_mk,sum_mul,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    ring
  · intro i _
    simp_rw [mul_assoc]
    exact ((integrable_vector μ v).bdd_mul (q (j i)).continuous.aestronglyMeasurable
      (ae_of_all _ (q (j i)).norm_coe_le_norm)).const_mul _


omit [SecondCountableTopology X] in
theorem inner_continuous (q r : C(X, ℝ)) :
    ⟪ContinuousMap.toLp 2 μ ℝ q,ContinuousMap.toLp 2 μ ℝ r⟫ =
      ∫ x, q x * r x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ q,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ r] with x hx hy
  change (ContinuousMap.toLp 2 μ ℝ r) x * (ContinuousMap.toLp 2 μ ℝ q) x = _
  rw [hx,hy,mul_comm]

/-- A relative separable approximation tests the transfer ratio on any
Hilbert realization of the measured Gram table. -/
theorem separable_ratio {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hk : ∀ x y, 0 ≤ K (x,y)) (hne : operator μ K ≠ 0) (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (j : ι → ι) (q : ι → C(X, ℝ)) (b : ι → E)
    (hgram : ∀ i k, ⟪b i,b k⟫ = ∫ x, q i x * q k x ∂μ)
    (h : ∀ x z, |(∑ i, q i x * q (j i) z) - kernelPower μ K n (x,z)| ≤
        δ * kernelPower μ K n (x,z)) :
    |ratio (compression j b) - ratio (operator μ K) ^ (n + 1)| ≤ 2 * δ := by
  have he := compression_eq j (b := b) (c := fun i ↦ ContinuousMap.toLp 2 μ ℝ (q i))
    (fun i k ↦ (hgram i k).trans (inner_continuous μ _ _).symm)
  obtain ⟨v,hv,_,ht⟩ := exists_nonneg_top μ K hs hk hne
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have heig : operator μ K u = ‖operator μ K‖ • u := by
    unfold u
    rw [map_smul, ht, smul_comm]
  have hsym := symmetric_operator μ K hs
  have : Nontrivial (Hilbert μ) := ⟨v,0,hv⟩
  rw [he, ← products_operator, ← ratio_pow hsym hu heig (Nat.succ_pos n),
    ← power_l2 μ K hs]
  apply ratio_stability _ (relative_operator_err μ (S := products j q) hd h)
  rw [power_l2 μ K hs, norm_pow_symm hsym]
  exact pow_pos (norm_pos_iff.mpr hne) _

/-- Two open slabs glued at their common section. -/
def joint (K L : C(X × X, ℝ)) : ℝ := ∫ x, side μ K x * side μ L x ∂μ

omit [SecondCountableTopology X] in
theorem gram_entry (K L : C(X × X, ℝ)) :
    (∫ x, column μ K x * column μ L x ∂μ) =
      joint μ K L / (Real.sqrt (weight μ K) * Real.sqrt (weight μ L)) := by
  simp only [column_apply,div_mul_div_comm,joint,integral_div]


private theorem cross_error {a b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hu : a ≤ Real.exp d * b) (hl : b ≤ Real.exp d * a) :
    |a - b| ≤ 2 * d * b := by
  have he : Real.exp d ≤ 1 + 2*d := by
    refine (Real.exp_bound_div_one_sub_of_interval hd (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlow : Real.exp (-d) * b ≤ a := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hl
  have hlo := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) hb
  exact abs_le.mpr ⟨by linarith [mul_nonneg hd hb],
    by linarith [mul_le_mul_of_nonneg_right he hb]⟩

/-- A uniform double-difference bound within each label, in
exponentiated form, suffices to approximate the physical gap ratio by
compression of a finite table. All normalizations refer to open integrals. -/
theorem ratio_from_open_tables {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hk : ∀ x y, 0 ≤ K (x,y)) (hne : operator μ K ≠ 0) (n : ℕ)
    (j : ι → ι) (A : ι → C(X × X, ℝ)) (b : ι → E)
    (ha : ∀ i x z, 0 ≤ A i (x,z)) (hw : ∀ i, 0 < weight μ (A i))
    (href : ∀ i x z, A (j i) (z,x) = A i (x,z))
    (hsum : ∀ x z, ∑ i, A i (x,z) = kernelPower μ K n (x,z))
    (hgram : ∀ i k, ⟪b i,b k⟫ = joint μ (A i) (A k) /
      (Real.sqrt (weight μ (A i)) * Real.sqrt (weight μ (A k))))
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hcross : ∀ i x z u v, A i (x,v) * A i (u,z) ≤
      Real.exp d * (A i (x,z) * A i (u,v))) :
    |ratio (compression j b) - ratio (operator μ K) ^ (n + 1)| ≤ 4 * d := by
  rw [show 4*d = 2*(2*d) by ring]
  refine separable_ratio μ hs hk hne n (by positivity) j (fun i ↦ column μ (A i))
    b (fun i k ↦ (hgram i k).trans (gram_entry μ _ _).symm) ?_
  intro x z
  rw [← hsum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  apply product_error μ (href i) (hw i) _ x z
  intro l r u v
  rw [mul_assoc (2*d)]
  exact cross_error (mul_nonneg (ha i _ _) (ha i _ _)) hd hd'
    (hcross i l r u v) (hcross i l v u r)

end OpenSlab

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
