/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianQuadraticSources
import Mettapedia.ProbabilityTheory.GaussianSourceTrace

/-!
# Protected quadratic subtractions under Gaussian block weakening

Convex averages of block restrictions preserve covariance rates. A
rectangular family of rows supported within the blocks commutes with the
restriction, so the bound for the covariance of those rows also persists.
This applies to a path-minimum forest interpolation by taking its finite
mixture of threshold partitions. The row support restriction allows the
selected quadratic forms to be subtracted after the interpolation.
-/

set_option autoImplicit false
noncomputable section

open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder Matrix

namespace Mettapedia.ProbabilityTheory.GaussianBlockWeakening

open GaussianQuadraticElimination GaussianQuadraticMoments GaussianQuadraticSources

variable {ι κ L T : Type*} [Fintype ι] [Fintype T]

/-- Restrict a matrix to pairs of entries in the same partition block. -/
def blockPart (b : ι → L) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if b i = b j then A i j else 0

private def blockVector (b : ι → L) (l : L) (v : ι → ℂ) : ι → ℂ :=
  fun i => if b i = l then v i else 0

private theorem sum_blockVector_mass [Fintype L] (b : ι → L) (v : ι → ℂ) :
    (∑ l : L, ∑ i, ‖blockVector b l v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp only [blockVector, apply_ite Norm.norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [sum_ite_eq]
    simp

private theorem quadratic_eq_sum (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic A v = ∑ i, ∑ j, (star (v i) * A i j * v j).re := by
  simp only [quadratic, dotProduct, mulVec, Pi.star_apply, mul_sum, Complex.re_sum, mul_assoc]

private theorem quadratic_blockPart [Fintype L] (b : ι → L) (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic (blockPart b A) v = ∑ l : L, quadratic A (blockVector b l v) := by
  simp only [quadratic_eq_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (b i)]
  · by_cases h : b i = b j
    · simp only [blockPart, blockVector, ite_true, ite_eq_left h, ite_eq_left h.symm]
    · simp [blockPart, blockVector, h, Ne.symm h]
  · intro l _ hl
    simp [blockVector, Ne.symm hl]
  · simp

/-- A rectangular row whose columns all lie in its block reads only
that block's covariance after weakening. -/
theorem gram_blockPart (b : ι → L) (c : κ → L) (A : Matrix ι ι ℂ) (R : Matrix κ ι ℂ)
    (hs : ∀ r i, c r ≠ b i → R r i = 0) :
    R * blockPart b A * Rᴴ = blockPart c (R * A * Rᴴ) := by
  ext r s
  by_cases h : c r = c s
  · rw [blockPart, ite_eq_left h]
    simp only [Matrix.mul_apply, sum_mul]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    by_cases hi : c r = b i
    · by_cases hj : c s = b j
      · simp [blockPart, hi.symm.trans (h.trans hj)]
      · simp [Matrix.conjTranspose_apply, hs s j hj]
    · simp [hs r i hi]
  · rw [blockPart, ite_eq_right h]
    simp only [Matrix.mul_apply, sum_mul]
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro i _
    by_cases hi : c r = b i
    · by_cases hj : c s = b j
      · have hb : b i ≠ b j := fun he => h (hi.trans (he.trans hj.symm))
        simp [blockPart, hb]
      · simp [Matrix.conjTranspose_apply, hs s j hj]
    · simp [hs r i hi]

/-- The threshold partitions of a forest give such a finite convex
combination, with weights equal to the threshold interval lengths. -/
def blockAverage (b : T → ι → L) (w : T → ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ t, (w t : ℂ) • blockPart (b t) A

private theorem quadratic_blockAverage (b : T → ι → L) (w : T → ℝ)
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic (blockAverage b w A) v = ∑ t, w t * quadratic (blockPart (b t) A) v := by
  simp only [blockAverage, quadratic, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem bounds_blockAverage [Fintype L] (b : T → ι → L) (w : T → ℝ) (A : Matrix ι ι ℂ)
    (hw : ∀ t, 0 ≤ w t) (hunit : ∑ t, w t = 1) {m M : ℝ}
    (hA : ∀ v, m * (∑ i, ‖v i‖ ^ 2) ≤ quadratic A v ∧ quadratic A v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (v : ι → ℂ) :
    m * (∑ i, ‖v i‖ ^ 2) ≤ quadratic (blockAverage b w A) v ∧
      quadratic (blockAverage b w A) v ≤ M * (∑ i, ‖v i‖ ^ 2) := by
  have hb (t : T) : m * (∑ i, ‖v i‖ ^ 2) ≤ quadratic (blockPart (b t) A) v ∧
      quadratic (blockPart (b t) A) v ≤ M * (∑ i, ‖v i‖ ^ 2) := by
    rw [quadratic_blockPart, ← sum_blockVector_mass (b t) v, mul_sum, mul_sum]
    exact ⟨sum_le_sum (fun l _ => (hA (blockVector (b t) l v)).1),
      sum_le_sum (fun l _ => (hA (blockVector (b t) l v)).2)⟩
  rw [quadratic_blockAverage]
  constructor
  · calc
      _ = ∑ t, w t * (m * (∑ i, ‖v i‖ ^ 2)) := by rw [← sum_mul, hunit, one_mul]
      _ ≤ _ := sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hb t).1 (hw t))
  · calc
      _ ≤ ∑ t, w t * (M * (∑ i, ‖v i‖ ^ 2)) :=
        sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hb t).2 (hw t))
      _ = _ := by rw [← sum_mul, hunit, one_mul]

omit [Fintype ι] in
theorem blockAverage_isHermitian (b : T → ι → L) (w : T → ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (blockAverage b w A).IsHermitian := by
  have hpart (t : T) : (blockPart (b t) A).IsHermitian := by
    ext i j
    have h := congrFun (congrFun hA.eq i) j
    simp only [Matrix.conjTranspose_apply] at h
    by_cases he : b t i = b t j
    · simpa only [blockPart, Matrix.conjTranspose_apply, ite_eq_left he, ite_eq_left he.symm] using h
    · simp [blockPart, Matrix.conjTranspose_apply, he, Ne.symm he]
  simp only [Matrix.IsHermitian, blockAverage, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, fun t => (hpart t).eq]

theorem gram_blockAverage (b : T → ι → L) (c : T → κ → L) (w : T → ℝ)
    (A : Matrix ι ι ℂ) (R : Matrix κ ι ℂ) (hs : ∀ t r i, c t r ≠ b t i → R r i = 0) :
    R * blockAverage b w A * Rᴴ = blockAverage c w (R * A * Rᴴ) := by
  simp only [blockAverage, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    fun t => gram_blockPart (b t) (c t) A R (hs t)]

theorem trace_blockAverage (b : T → ι → L) (w : T → ℝ) (A : Matrix ι ι ℂ)
    (hunit : ∑ t, w t = 1) : (blockAverage b w A).trace = A.trace := by
  have hdiag (i : ι) : blockAverage b w A i i = A i i := by
    simp only [blockAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      blockPart, eq_self, ite_true]
    rw [← sum_mul, ← Complex.ofReal_sum, hunit, Complex.ofReal_one, one_mul]
  simp only [Matrix.trace, Matrix.diag, hdiag]

/-- An upper bound for the covariance Gram on supported rows passes
through the same weakening, even if the rows overlap within a block. -/
theorem gram_upper_blockAverage [Fintype κ] [Fintype L]
    (b : T → ι → L) (c : T → κ → L) (w : T → ℝ)
    (A : Matrix ι ι ℂ) (R : Matrix κ ι ℂ) (hs : ∀ t r i, c t r ≠ b t i → R r i = 0)
    (hw : ∀ t, 0 ≤ w t) (hunit : ∑ t, w t = 1) {q : ℝ}
    (hq : ∀ v, quadratic (R * A * Rᴴ) v ≤ q * (∑ r, ‖v r‖ ^ 2)) (v : κ → ℂ) :
    quadratic (R * blockAverage b w A * Rᴴ) v ≤ q * (∑ r, ‖v r‖ ^ 2) := by
  rw [gram_blockAverage b c w A R hs, quadratic_blockAverage]
  have hpart (t : T) : quadratic (blockPart (c t) (R * A * Rᴴ)) v ≤ q * (∑ r, ‖v r‖ ^ 2) := by
    rw [quadratic_blockPart, ← sum_blockVector_mass (c t) v, mul_sum]
    exact sum_le_sum (fun l _ => hq (blockVector (c t) l v))
  calc
    _ ≤ ∑ t, w t * (q * (∑ r, ‖v r‖ ^ 2)) :=
      sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hpart t) (hw t))
    _ = _ := by rw [← sum_mul, hunit, one_mul]

variable [Fintype κ] [DecidableEq ι]

/-- The source-space inequality is also sufficient to retain the stated
fraction of the free precision after removing its quadratic rows. -/
theorem source_quadratic_le_of_gram (H : Matrix ι ι ℂ) (R : Matrix κ ι ℂ)
    (hH : H.PosDef) {q : ℝ} (hq : 0 < q)
    (hR : ∀ v, quadratic (sourceCovariance H R) v ≤ q * (∑ r, ‖v r‖ ^ 2))
    (x : ι → ℂ) : (∑ r, ‖(R *ᵥ x) r‖ ^ 2) ≤ q * quadratic H x := by
  let d := Rᴴ *ᵥ (R *ᵥ x)
  have hS : source d x = ∑ r, ‖(R *ᵥ x) r‖ ^ 2 := by
    change (star d ⬝ᵥ x).re = _
    rw [real_dot_symm, ← adjoint_dot, ← normSum_eq_dot, Complex.ofReal_re]
  have hQ : quadratic H⁻¹ d ≤ q * (∑ r, ‖(R *ᵥ x) r‖ ^ 2) := by
    rw [← sourceCovariance_quadratic H R]
    exact hR _
  have hp := (Complex.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg
    ((q : ℂ) • x - H⁻¹ *ᵥ d))).1
  change 0 ≤ quadratic H ((q : ℂ) • x - H⁻¹ *ᵥ d) at hp
  have hs : source d ((q : ℂ) • x) = q * source d x := by
    simp only [source, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have he := complete_square H hH d ((q : ℂ) • x) 1
  rw [quadratic_real_smul, hs, hS] at he
  simp only [Complex.ofReal_one, one_smul, one_mul, one_pow] at he
  exact (mul_le_mul_iff_left₀ hq).mp (by nlinarith only [hp, he, hQ])

/-- Keep a fixed fraction of the weakened precision whenever the
subtracted quadratic has a strict source-space bound. -/
theorem tiltedPrecision_lower_of_gram (H : Matrix ι ι ℂ) (R : Matrix κ ι ℂ)
    (hH : H.PosDef) {q : ℝ} (hq : 0 < q)
    (hR : ∀ v, quadratic (sourceCovariance H R) v ≤ q * (∑ r, ‖v r‖ ^ 2))
    (x : ι → ℂ) : (1 - q) * quadratic H x ≤ quadratic (tiltedPrecision H R 1) x := by
  rw [tiltedPrecision_quadratic, one_mul]
  linarith only [source_quadratic_le_of_gram H R hH hq hR x]

private theorem inverse_quadratic_lower (C : Matrix ι ι ℂ) (hC : C.PosDef)
    {M : ℝ} (hM : 0 < M) (hupper : ∀ v, quadratic C v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (x : ι → ℂ) : (∑ i, ‖x i‖ ^ 2) / M ≤ quadratic C⁻¹ x := by
  have hp := (Complex.nonneg_iff.mp (hC.posSemidef.dotProduct_mulVec_nonneg
    (((M⁻¹ : ℝ) : ℂ) • x - C⁻¹ *ᵥ x))).1
  change 0 ≤ quadratic C (((M⁻¹ : ℝ) : ℂ) • x - C⁻¹ *ᵥ x) at hp
  have hs : source x (((M⁻¹ : ℝ) : ℂ) • x) = M⁻¹ * (∑ i, ‖x i‖ ^ 2) := by
    simp only [source, dotProduct_smul, smul_eq_mul, ← normSum_eq_dot, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have he := complete_square C hC x (((M⁻¹ : ℝ) : ℂ) • x) 1
  rw [quadratic_real_smul, hs] at he
  simp only [Complex.ofReal_one, one_smul, one_mul, one_pow] at he
  have hm := mul_inv_cancel₀ hM.ne'
  have h := mul_le_mul_of_nonneg_left (hupper x) (sq_nonneg M⁻¹)
  have hmul : M⁻¹ ^ 2 * (M * ∑ i, ‖x i‖ ^ 2) = M⁻¹ * ∑ i, ‖x i‖ ^ 2 := by
    linear_combination (M⁻¹ * ∑ i, ‖x i‖ ^ 2) * hm
  rw [hmul] at h
  rw [div_eq_mul_inv, mul_comm _ M⁻¹]
  linarith only [hp, he, h]

/-- Inverse covariance after weakening and subtracting the supported rows.
The floor depends on the initial upper covariance bound and source-space
reserve, with no dependence on the number of blocks or their overlap
before taking overlap components. -/
theorem protected_after_blockAverage [Fintype L]
    (b : T → ι → L) (c : T → κ → L) (w : T → ℝ)
    (A : Matrix ι ι ℂ) (R : Matrix κ ι ℂ) (hs : ∀ t r i, c t r ≠ b t i → R r i = 0)
    (hw : ∀ t, 0 ≤ w t) (hunit : ∑ t, w t = 1) (hA : A.IsHermitian) {m M q : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1)
    (hbound : ∀ v, m * (∑ i, ‖v i‖ ^ 2) ≤ quadratic A v ∧ quadratic A v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (hgram : ∀ v, quadratic (R * A * Rᴴ) v ≤ q * (∑ r, ‖v r‖ ^ 2)) (x : ι → ℂ) :
    ((1 - q) / M) * (∑ i, ‖x i‖ ^ 2) ≤
      quadratic (tiltedPrecision (blockAverage b w A)⁻¹ R 1) x := by
  let C := blockAverage b w A
  have hb (v : ι → ℂ) := bounds_blockAverage b w A hw hunit hbound v
  have hC := posDef_of_lower C (blockAverage_isHermitian b w hA) hm (fun v => (hb v).1)
  have hi : C⁻¹⁻¹ = C :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  have hg (v : κ → ℂ) : quadratic (sourceCovariance C⁻¹ R) v ≤ q * (∑ r, ‖v r‖ ^ 2) := by
    rw [sourceCovariance, hi]
    exact gram_upper_blockAverage b c w A R hs hw hunit hgram v
  calc
    _ = (1 - q) * ((∑ i, ‖x i‖ ^ 2) / M) := by ring
    _ ≤ (1 - q) * quadratic C⁻¹ x := mul_le_mul_of_nonneg_left
      (inverse_quadratic_lower C hC hM (fun v => (hb v).2) x) (sub_nonneg.mpr hq')
    _ ≤ _ := tiltedPrecision_lower_of_gram C⁻¹ R hC.inv hq hg x

/-- Trace and mean energy of the supported rows bound the affine moment
under every weakening. The trace is taken before weakening. -/
theorem real_affine_moment_le_after_blockAverage [Fintype L]
    (b : T → ι → L) (c : T → κ → L) (w : T → ℝ)
    (A : Matrix ι ι ℂ) (R : Matrix κ ι ℂ) (hs : ∀ t r i, c t r ≠ b t i → R r i = 0)
    (hw : ∀ t, 0 ≤ w t) (hunit : ∑ t, w t = 1) (hA : A.IsHermitian)
    (hAre : ∀ i j, (A i j).im = 0) (hRre : ∀ r i, (R r i).im = 0) {m M q : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hq' : q < 1)
    (hbound : ∀ v, m * (∑ i, ‖v i‖ ^ 2) ≤ quadratic A v ∧ quadratic A v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (hgram : ∀ v, quadratic (R * A * Rᴴ) v ≤ q * (∑ r, ‖v r‖ ^ 2)) (μ : ι → ℝ) :
    (∫ z : ι → ℝ, Real.exp (sourceEnergy R (realEmbed μ) (realEmbed z))
      ∂realLaw (blockAverage b w A)⁻¹) ≤
        Real.exp (((∑ r, ‖(R *ᵥ realEmbed μ) r‖ ^ 2) + (R * A * Rᴴ).trace.re) /
          (2 * (1 - q))) := by
  let C := blockAverage b w A
  have hC := posDef_of_lower C (blockAverage_isHermitian b w hA) hm
    (fun v => (bounds_blockAverage b w A hw hunit hbound v).1)
  have hi : C⁻¹⁻¹ = C :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  have hpart (t : T) (i j : ι) : (blockPart (b t) A i j).im = 0 := by
    by_cases h : b t i = b t j <;> simp [blockPart, h, hAre]
  have hCre (i j : ι) : (C i j).im = 0 := by
    simp only [C, blockAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, hpart, Complex.ofReal_im, mul_zero, zero_mul,
      add_zero, sum_const_zero]
  have hHre := real_entries_inv C hCre
  have hg (v : κ → ℂ) : quadratic (sourceCovariance C⁻¹ R) v ≤ q * (∑ r, ‖v r‖ ^ 2) := by
    rw [sourceCovariance, hi]
    exact gram_upper_blockAverage b c w A R hs hw hunit hgram v
  let D := Real.sqrt q⁻¹ • R
  have hq_inv : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
  have hDre := real_entries_real_smul R hRre (Real.sqrt q⁻¹)
  have hmass (v : ι → ℂ) : (∑ r, ‖(D *ᵥ v) r‖ ^ 2) = q⁻¹ * (∑ r, ‖(R *ᵥ v) r‖ ^ 2) :=
    normSquare_scaled R hq_inv v
  have hD (v : ι → ℂ) : (∑ r, ‖(D *ᵥ v) r‖ ^ 2) ≤ quadratic C⁻¹ v := by
    rw [hmass]
    calc
      _ ≤ q⁻¹ * (q * quadratic C⁻¹ v) :=
        mul_le_mul_of_nonneg_left (source_quadratic_le_of_gram C⁻¹ R hC.inv hq hg v) hq_inv
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  have hsource (z : ι → ℝ) : q * sourceEnergy D (realEmbed μ) (realEmbed z) =
      sourceEnergy R (realEmbed μ) (realEmbed z) := by
    change q * sourceEnergy (Real.sqrt q⁻¹ • R) _ _ = _
    rw [sourceEnergy_scaled R hq_inv, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  have htrace : GaussianSourceTrace.leverage C⁻¹ D = q⁻¹ * (R * A * Rᴴ).trace.re := by
    unfold GaussianSourceTrace.leverage sourceCovariance
    rw [hi]
    change ((Real.sqrt q⁻¹ • R) * C * (Real.sqrt q⁻¹ • R)ᴴ).trace.re = _
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hq_inv]
    rw [gram_blockAverage b c w A R hs, Matrix.trace_smul, trace_blockAverage c w _ hunit]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hlog := (GaussianSourceTrace.real_source_entropy C⁻¹ D hC.inv hHre hDre
    hD hq.le hq' μ).2
  have hshift := (minimumShift_bounds C⁻¹ D hC.inv hD hq.le hq' (realEmbed μ)).2
  have hpos := sourceEnergy_real_moment_pos C⁻¹ D hC.inv hHre hDre q μ
    (tiltedPrecision_posDef C⁻¹ D hC.inv hD hq.le hq')
  simp_rw [hsource] at hlog hpos
  rw [htrace, ← mul_assoc, show q / (2 * (1 - q)) * q⁻¹ = 1 / (2 * (1 - q)) by
    field_simp] at hlog
  rw [hmass, show ∀ u : ℝ, q / (1 - q) * (q⁻¹ * u) / 2 = u / (2 * (1 - q)) by
    intro u
    field_simp] at hshift
  rw [← Real.exp_log hpos]
  change Real.exp _ ≤ Real.exp _
  apply Real.exp_le_exp.mpr
  rw [add_div]
  rw [show 1 / (2 * (1 - q)) * (R * A * Rᴴ).trace.re =
    (R * A * Rᴴ).trace.re / (2 * (1 - q)) by ring] at hlog
  linarith only [hlog, hshift]

section Coefficients

variable {J : Type*} [Fintype J]

private theorem sum_product_le_product_tsum (f : J → ℕ → ℝ)
    (hn : ∀ j n, 0 ≤ f j n) (hs : ∀ j, Summable (f j)) (F : Finset (J → ℕ)) :
    (∑ a ∈ F, ∏ j, f j (a j)) ≤ ∏ j, ∑' n, f j n := by
  let bound := F.sup (fun a => (univ : Finset J).sup a) + 1
  let rectangle := Fintype.piFinset (fun _ : J => range bound)
  have hsub : F ⊆ rectangle := by
    intro a ha
    apply Fintype.mem_piFinset.mpr
    intro j
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((le_sup (s := (univ : Finset J)) (f := a) (mem_univ j)).trans
      (le_sup (s := F) (f := fun b => (univ : Finset J).sup b) ha))
  calc
    _ ≤ ∑ a ∈ rectangle, ∏ j, f j (a j) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => prod_nonneg (fun j _ => hn j (a j)))
    _ = ∏ j, ∑ n ∈ range bound, f j n := by
      rw [prod_univ_sum]
    _ ≤ _ := prod_le_prod₀ (fun j _ => sum_nonneg (fun n _ => hn j n))
      (fun j _ => (hs j).sum_le_tsum _ (fun n _ => hn j n))

private theorem inverse_one_sub_le_exp {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hp : 0 < 1 - x := by linarith
  have hxinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  have hr : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    have he : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp
      ring
    rw [he]
    exact (div_le_iff₀ hp).mpr (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hhalf)])
  calc
    _ = Real.exp (Real.log (1 - x)⁻¹) := (Real.exp_log (inv_pos.mpr hp)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hxinv.trans hr)

private theorem geom_prod_le_exp (r : J → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hhalf : ∀ j, r j ≤ 1 / 2) :
    (∏ j, (1 - r j)⁻¹) ≤ Real.exp (2 * ∑ j, r j) := by
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun j _ => inv_nonneg.mpr (by linarith [hhalf j]))
    (fun j _ => inverse_one_sub_le_exp (hr j) (hhalf j))

/-- Entrywise Cauchy ratios cost the sum of those ratios across the
polydisc. The number of available coordinates need not enter the bound. -/
theorem tsum_geometric_coefficients_le (r : J → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hhalf : ∀ j, r j ≤ 1 / 2) (u : (J → ℕ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ a, 0 ≤ u a) (hu : ∀ a, u a ≤ M * ∏ j, r j ^ a j) :
    Summable u ∧ (∑' a, u a) ≤ M * Real.exp (2 * ∑ j, r j) := by
  have hgeom (j : J) : Summable (fun n : ℕ => r j ^ n) :=
    summable_geometric_of_lt_one (hr j) (by linarith [hhalf j])
  have hsum (F : Finset (J → ℕ)) : ∑ a ∈ F, u a ≤ M * Real.exp (2 * ∑ j, r j) := by
    calc
      _ ≤ ∑ a ∈ F, M * ∏ j, r j ^ a j := sum_le_sum (fun a _ => hu a)
      _ = M * ∑ a ∈ F, ∏ j, r j ^ a j := (mul_sum ..).symm
      _ ≤ M * ∏ j, ∑' n : ℕ, r j ^ n :=
        mul_le_mul_of_nonneg_left (sum_product_le_product_tsum _
          (fun j n => pow_nonneg (hr j) n) hgeom F) hM
      _ ≤ _ := by
        have he (j : J) : (∑' n : ℕ, r j ^ n) = (1 - r j)⁻¹ :=
          tsum_geometric_of_lt_one (hr j) (by linarith [hhalf j])
        simp_rw [he]
        exact mul_le_mul_of_nonneg_left (geom_prod_le_exp r hr hhalf) hM
  exact ⟨summable_of_sum_le h0 hsum, Real.tsum_le_of_sum_le h0 hsum⟩

private theorem hasSum_marked_geometric {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * x ^ n) ((1 - x)⁻¹ * (1 - x)⁻¹) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hx1
  have hh := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
    (hasSum_geometric_of_norm_lt_one hnorm)
  have he : x / (1 - x) ^ 2 + (1 - x)⁻¹ = (1 - x)⁻¹ * (1 - x)⁻¹ := by
    field_simp [(sub_pos.mpr hx1).ne']
    ring
  rw [he] at hh
  simpa only [add_mul, one_mul] using hh

/-- One distinguished occurrence of a coordinate has one additional
geometric factor. This counts a marked label even when its unmarked
coordinate radius has ratio zero. -/
theorem tsum_marked_geometric_coefficients_le (r : J → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hhalf : ∀ j, r j ≤ 1 / 2) (j : J) (u : (J → ℕ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ a, 0 ≤ u a) (hu : ∀ a, u a ≤ M * (a j + 1 : ℝ) * ∏ i, r i ^ a i) :
    Summable u ∧ (∑' a, u a) ≤ 2 * M * Real.exp (2 * ∑ i, r i) := by
  let f (i : J) (n : ℕ) := (if i = j then n + 1 else 1 : ℝ) * r i ^ n
  have hnonneg (i : J) (n : ℕ) : 0 ≤ f i n := by
    unfold f
    exact mul_nonneg (by split <;> positivity) (pow_nonneg (hr i) n)
  have hsumF (i : J) : HasSum (f i)
      ((if i = j then (1 - r j)⁻¹ else 1) * (1 - r i)⁻¹) := by
    by_cases h : i = j
    · subst i
      simpa only [f, eq_self, ite_true] using hasSum_marked_geometric (hr j) (by linarith [hhalf j])
    · simpa only [f, ite_eq_right h, one_mul] using hasSum_geometric_of_lt_one (hr i)
        (by linarith [hhalf i])
  have hpick (v : J → ℝ) : (∏ i, if i = j then v i else 1) = v j := by
    rw [prod_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hprod (a : J → ℕ) : (∏ i, f i (a i)) = (a j + 1 : ℝ) * ∏ i, r i ^ a i := by
    simp only [f, prod_mul_distrib, hpick]
  have hfac : (1 - r j)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith [hhalf j] : 0 < 1 - r j)]
    linarith [hhalf j]
  have hsum (F : Finset (J → ℕ)) : ∑ a ∈ F, u a ≤ 2 * M * Real.exp (2 * ∑ i, r i) := by
    calc
      _ ≤ ∑ a ∈ F, M * ∏ i, f i (a i) := sum_le_sum (fun a _ => by
        simpa only [hprod, mul_assoc] using hu a)
      _ = M * ∑ a ∈ F, ∏ i, f i (a i) := (mul_sum ..).symm
      _ ≤ M * ∏ i, ∑' n, f i n := mul_le_mul_of_nonneg_left
        (sum_product_le_product_tsum f hnonneg (fun i => (hsumF i).summable) F) hM
      _ = M * ((1 - r j)⁻¹ * ∏ i, (1 - r i)⁻¹) := by
        simp only [fun i => (hsumF i).tsum_eq, prod_mul_distrib, hpick]
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm M]
        have hn : 0 ≤ ∏ i, (1 - r i)⁻¹ :=
          prod_nonneg (s := (univ : Finset J)) (fun i _ => inv_nonneg.mpr (by linarith [hhalf i]))
        exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hM) (geom_prod_le_exp r hr hhalf)
          hn (by positivity)
  exact ⟨summable_of_sum_le h0 hsum, Real.tsum_le_of_sum_le h0 hsum⟩

end Coefficients

end Mettapedia.ProbabilityTheory.GaussianBlockWeakening
