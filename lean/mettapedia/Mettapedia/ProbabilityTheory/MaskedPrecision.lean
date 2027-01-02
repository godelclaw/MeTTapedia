/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.FiniteRangeLogDet
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Principal precisions on a fixed coordinate space

Extend a principal restriction by identity on the other coordinates.
This keeps its determinant and quadratic bounds explicit. The diagonal
of a logarithm polynomial only reads the mask on a bounded ball.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Finset Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent
open Mettapedia.ProbabilityTheory.FiniteRangeLogDet

namespace Mettapedia.ProbabilityTheory.MaskedPrecision

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal block on `s`, extended by the identity on its complement. -/
def pad (s : Finset ι) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if i ∈ s ∧ j ∈ s then H i j else (1 : Matrix ι ι ℂ) i j

/-- Extend projected coordinates by zero. -/
def project (s : Finset ι) (v : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ s then v i else 0

theorem det_pad (s : Finset ι) (H : Matrix ι ι ℂ) :
    (pad s H).det = (H.submatrix Subtype.val Subtype.val : Matrix s s ℂ).det := by
  have hr : Matrix.of (s.piecewise (pad s H).row (1 : Matrix ι ι ℂ).row) = pad s H := by
    ext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, pad, hi]
  calc
    _ = (Matrix.of (s.piecewise (pad s H).row (1 : Matrix ι ι ℂ).row)).det :=
      congrArg Matrix.det hr.symm
    _ = ((pad s H).submatrix Subtype.val Subtype.val : Matrix s s ℂ).det :=
      Matrix.det_piecewise_one_eq_submatrix_det _ _
    _ = _ := by
      congr 1
      ext i j
      simp [pad, i.prop, j.prop]

omit [Fintype ι] in
theorem pad_isHermitian (s : Finset ι) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : (pad s H).IsHermitian := by
  change (pad s H)ᴴ = pad s H
  ext i j
  change star (pad s H j i) = pad s H i j
  by_cases hij : i ∈ s ∧ j ∈ s
  · have hji : j ∈ s ∧ i ∈ s := hij.symm
    simpa only [pad, ite_eq_left hij, ite_eq_left hji, ← conjTranspose_apply] using
      (congrArg (fun A : Matrix ι ι ℂ => A i j) hH.eq)
  · have hji : ¬ (j ∈ s ∧ i ∈ s) := fun h => hij h.symm
    simpa only [pad, ite_eq_right hij, ite_eq_right hji, ← conjTranspose_apply] using
      (congrArg (fun A : Matrix ι ι ℂ => A i j) (Matrix.isHermitian_one (α := ℂ)).eq)

theorem pad_mulVec (s : Finset ι) (H : Matrix ι ι ℂ) (v : ι → ℂ) :
    (pad s H) *ᵥ v = project s (H *ᵥ project s v) + project sᶜ v := by
  funext i
  by_cases hi : i ∈ s
  · simp only [Pi.add_apply, project, hi, ite_true, mem_compl, not_true_eq_false,
      ite_false, add_zero, mulVec, dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ s
    · simp [pad, hi, hj]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [pad, hi, hj, Matrix.one_apply_ne hne]
  · have hrow : (pad s H).row i = (1 : Matrix ι ι ℂ).row i := by
      funext j
      simp [pad, hi]
    have hv : ((pad s H) *ᵥ v) i = ((1 : Matrix ι ι ℂ) *ᵥ v) i :=
      congrArg (fun a => a ⬝ᵥ v) hrow
    simpa [project, hi] using hv

/-- The displacement between a full quadratic trial and a constrained trial
has zero full score on the active set. Its padded score is determined by
the displacement on the complement. -/
theorem pad_mulVec_of_active_score_zero (s : Finset ι) (H : Matrix ι ι ℂ) (v : ι → ℂ)
    (hscore : project s (H *ᵥ v) = 0) :
    (pad s H) *ᵥ v = project sᶜ v - project s (H *ᵥ project sᶜ v) := by
  have hv : project s v + project sᶜ v = v := by
    funext i
    by_cases hi : i ∈ s <;> simp [project, hi]
  have ha : project s (H *ᵥ v) =
      project s (H *ᵥ project s v) + project s (H *ᵥ project sᶜ v) := by
    calc
      _ = project s (H *ᵥ (project s v + project sᶜ v)) := by rw [hv]
      _ = _ := by
        rw [mulVec_add]
        funext i
        by_cases hi : i ∈ s <;> simp [project, hi]
  rw [hscore] at ha
  rw [pad_mulVec, eq_neg_of_add_eq_zero_left ha.symm]
  abel

private theorem dot_project (s : Finset ι) (u v : ι → ℂ) :
    star u ⬝ᵥ project s v = star (project s u) ⬝ᵥ v := by
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [project, hi, Pi.star_apply]

/-- The added diagonal is exactly the counting mass on pinned coordinates. -/
theorem pad_quadratic (s : Finset ι) (H : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic (pad s H) v = quadratic H (project s v) + ∑ i, ‖project sᶜ v i‖ ^ 2 := by
  have h : star v ⬝ᵥ project sᶜ v = star (project sᶜ v) ⬝ᵥ project sᶜ v := by
    unfold dotProduct
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [project, hi, Pi.star_apply]
  unfold quadratic
  rw [pad_mulVec, dotProduct_add, Complex.add_re, dot_project s, h,
    ← normSum_eq_dot, Complex.ofReal_re]

private theorem normSum_project (s : Finset ι) (v : ι → ℂ) :
    (∑ i, ‖v i‖ ^ 2) = (∑ i, ‖project s v i‖ ^ 2) + ∑ i, ‖project sᶜ v i‖ ^ 2 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [project, hi]

/-- The spectral bounds need only hold on the free directions. -/
theorem pad_bounds_on_support (s : Finset ι) (H : Matrix ι ι ℂ) {γ M : ℝ}
    (hγ : γ ≤ 1) (hM : 1 ≤ M)
    (hlo : ∀ v : ι → ℂ, (∀ i ∉ s, v i = 0) → γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, (∀ i ∉ s, v i = 0) → quadratic H v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (v : ι → ℂ) :
    γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic (pad s H) v ∧
      quadratic (pad s H) v ≤ M * (∑ i, ‖v i‖ ^ 2) := by
  have hmass : 0 ≤ ∑ i, ‖project sᶜ v i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hfree : ∀ i ∉ s, project s v i = 0 := fun i hi => by simp [project, hi]
  rw [pad_quadratic, normSum_project s, mul_add, mul_add]
  constructor
  · exact add_le_add (hlo _ hfree) (by simpa using mul_le_mul_of_nonneg_right hγ hmass)
  · exact add_le_add (hhi _ hfree) (by simpa using mul_le_mul_of_nonneg_right hM hmass)

theorem pad_bounds (s : Finset ι) (H : Matrix ι ι ℂ) {γ M : ℝ}
    (hγ : γ ≤ 1) (hM : 1 ≤ M)
    (hlo : ∀ v : ι → ℂ, γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, quadratic H v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (v : ι → ℂ) :
    γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic (pad s H) v ∧
      quadratic (pad s H) v ≤ M * (∑ i, ‖v i‖ ^ 2) :=
  pad_bounds_on_support s H hγ hM (fun u _ => hlo u) (fun u _ => hhi u) v

theorem log_det_principal_eq_sum_on_support (s : Finset ι) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hlo : ∀ v : ι → ℂ, (∀ i ∉ s, v i = 0) → γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v) :
    Real.log (H.submatrix Subtype.val Subtype.val : Matrix s s ℂ).det.re =
      ∑ i, (cfc Real.log (pad s H) i i).re := by
  have hpad : ∀ v : ι → ℂ, γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic (pad s H) v := by
    intro v
    have hmass : 0 ≤ ∑ i, ‖project sᶜ v i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [pad_quadratic, normSum_project s, mul_add]
    exact add_le_add (hlo _ (fun i hi => by simp [project, hi]))
      (by simpa using mul_le_mul_of_nonneg_right hγ₁ hmass)
  rw [← det_pad, ← trace_log_eq_logdet _ (posDef_of_lower _ (pad_isHermitian s hH) hγ hpad)]
  simp [Matrix.trace]

theorem log_det_principal_eq_sum (s : Finset ι) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hlo : ∀ v : ι → ℂ, γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v) :
    Real.log (H.submatrix Subtype.val Subtype.val : Matrix s s ℂ).det.re =
      ∑ i, (cfc Real.log (pad s H) i i).re :=
  log_det_principal_eq_sum_on_support s hH hγ hγ₁ (fun v _ => hlo v)

section Geometry

variable [PseudoMetricSpace ι]

omit [Fintype ι] in
theorem pad_finiteRange (s : Finset ι) {H : Matrix ι ι ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hH : FiniteRange H R) : FiniteRange (pad s H) R := by
  intro i j hij
  have hne : i ≠ j := by
    intro h
    subst j
    exact hR.not_gt (by simpa using hij)
  simp [pad, hH i j hij, Matrix.one_apply_ne hne]

/-- The diagonal approximation uses only those mask bits in the indicated
ball. The matrix and the finite-range cutoff are common to the two masks. -/
theorem logPolynomial_pad_diagonal_eq (s t : Finset ι) (H : Matrix ι ι ℂ)
    (M : ℝ) {R : ℝ} (hR : 0 ≤ R) (hH : FiniteRange H R) (N : ℕ) (i : ι)
    (hbits : ∀ j, dist i j ≤ ((N : ℝ) + 1) * R → (j ∈ s ↔ j ∈ t)) :
    logPolynomial (pad s H) M N i i = logPolynomial (pad t H) M N i i := by
  have hrow (x : ι) (hx : dist i x ≤ (N : ℝ) * R) (y : ι) :
      pad s H x y = pad t H x y := by
    by_cases hy : dist x y ≤ R
    · have hx' : dist i x ≤ ((N : ℝ) + 1) * R := by linarith
      have hy' : dist i y ≤ ((N : ℝ) + 1) * R :=
        (dist_triangle i x y).trans (by linarith)
      simp only [pad, hbits x hx', hbits y hy']
    · rw [pad_finiteRange s hR hH x y (lt_of_not_ge hy),
        pad_finiteRange t hR hH x y (lt_of_not_ge hy)]
  have hp := pow_row_eq_of_local_rows (step (pad s H) M) (step (pad t H) M)
    hR (step_range _ _ hR (pad_finiteRange s hR hH)) i N
    (fun x hx y => by simp only [step, Matrix.sub_apply, Matrix.smul_apply, hrow x hx y])
  simp only [logPolynomial, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
  apply congrArg (fun z : ℂ => Real.log M • (1 : Matrix ι ι ℂ) i i - z)
  apply sum_congr rfl
  intro k hk
  rw [hp (k+1) (Nat.succ_le_of_lt (mem_range.mp hk)) i]

/-- Changing remote mask bits changes the true diagonal log by the local
polynomial error at each mask, with no matrix-size factor. -/
theorem norm_log_pad_diagonal_sub_le (s t : Finset ι) {H : Matrix ι ι ℂ}
    (hHermitian : H.IsHermitian) {γ M R : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hγM : γ < M) (hM : 1 ≤ M) (hR : 0 ≤ R) (hH : FiniteRange H R)
    (hlo : ∀ v : ι → ℂ, γ * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, quadratic H v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (N : ℕ) (i : ι)
    (hbits : ∀ j, dist i j ≤ ((N : ℝ) + 1) * R → (j ∈ s ↔ j ∈ t)) :
    ‖cfc Real.log (pad s H) i i - cfc Real.log (pad t H) i i‖ ≤
      2 * ((1-γ/M)^(N+1) / (1-(1-γ/M))) := by
  let e := (1-γ/M)^(N+1) / (1-(1-γ/M))
  have hentry (u : Finset ι) :
      ‖cfc Real.log (pad u H) i i - logPolynomial (pad u H) M N i i‖ ≤ e := by
    have hl := fun v => (pad_bounds u H hγ₁ hM hlo hhi v).1
    have hu := fun v => (pad_bounds u H hγ₁ hM hlo hhi v).2
    have hpos := posDef_of_lower (pad u H) (pad_isHermitian u hHermitian) hγ hl
    exact (entry_norm_le (cfc Real.log (pad u H) - logPolynomial (pad u H) M N) i i).trans
      (log_remainder_norm (pad u H) hpos hγ hγM hl hu N)
  have he := logPolynomial_pad_diagonal_eq s t H M hR hH N i hbits
  calc
    _ = ‖(cfc Real.log (pad s H) i i - logPolynomial (pad s H) M N i i) +
        -(cfc Real.log (pad t H) i i - logPolynomial (pad t H) M N i i)‖ := by
      rw [← he]
      congr 1
      ring
    _ ≤ _ := by
      rw [two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hentry s) (by rw [norm_neg]; exact hentry t))

end Geometry

end Mettapedia.ProbabilityTheory.MaskedPrecision
