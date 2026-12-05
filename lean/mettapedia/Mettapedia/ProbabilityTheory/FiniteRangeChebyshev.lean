/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.MaskedPrecision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev inverse polynomials on positive precision matrices

The operator residual uses the square-root spectral rate. Both the
residual and its divided complement retain finite propagation and
exact dependence on local matrix rows.
-/

noncomputable section
set_option autoImplicit false

open Finset Matrix Polynomial
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Mettapedia.ProbabilityTheory.FiniteRangeChebyshev

open Polynomial.Chebyshev (T T_real_cosh abs_eval_T_real_le_one one_le_eval_T_real)
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination (quadratic)
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent (FiniteRange finiteRange_pow)
open Mettapedia.ProbabilityTheory.FiniteRangeLogDet (eigenvalues_bounds pow_row_eq_of_local_rows)
open Mettapedia.ProbabilityTheory.MaskedPrecision (pad pad_finiteRange)

private def intervalMap (g M : ℝ) : ℝ[X] := C ((M+g)/(M-g)) - C (2/(M-g)) * X

/-- The Chebyshev polynomial on the spectral interval, normalized at zero. -/
def residual (g M : ℝ) (N : ℕ) : ℝ[X] :=
  C (((T ℝ N).eval ((M+g)/(M-g)))⁻¹) * (T ℝ N).comp (intervalMap g M)

/-- The numerator of the inverse approximation vanishes at zero. -/
def inversePolynomial (g M : ℝ) (N : ℕ) : ℝ[X] := (1 - residual g M N).divX

private theorem intervalMap_eval (g M x : ℝ) :
    (intervalMap g M).eval x = (M+g-2*x)/(M-g) := by
  simp [intervalMap, sub_div, div_mul_eq_mul_div]

private theorem intervalMap_eval_abs_le_one {g M x : ℝ} (h : g < M)
    (hg : g ≤ x) (hM : x ≤ M) : |(intervalMap g M).eval x| ≤ 1 := by
  rw [intervalMap_eval, abs_le]
  have hd : 0 < M-g := sub_pos.mpr h
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

private theorem one_le_center {g M : ℝ} (hg : 0 < g) (h : g < M) :
    1 ≤ (M+g)/(M-g) := by
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  linarith

@[simp] theorem residual_eval_zero {g M : ℝ} (hg : 0 < g) (h : g < M) (N : ℕ) :
    (residual g M N).eval 0 = 1 := by
  simp only [residual, eval_mul, eval_C, eval_comp, intervalMap_eval, mul_zero, sub_zero]
  exact inv_mul_cancel₀ (zero_lt_one.trans_le (one_le_eval_T_real _ (one_le_center hg h))).ne'

theorem residual_natDegree_le (g M : ℝ) (N : ℕ) : (residual g M N).natDegree ≤ N := by
  have hmap : (intervalMap g M).natDegree ≤ 1 := by
    unfold intervalMap
    apply (natDegree_sub_le _ _).trans
    refine max_le (by simp) ?_
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  simpa [Polynomial.Chebyshev.natDegree_T] using Nat.mul_le_mul_left (T ℝ N).natDegree hmap

theorem inversePolynomial_natDegree_le (g M : ℝ) (N : ℕ) :
    (inversePolynomial g M N).natDegree ≤ N - 1 := by
  rw [inversePolynomial, natDegree_divX_eq_natDegree_tsub_one]
  apply Nat.sub_le_sub_right _ 1
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (residual_natDegree_le g M N))

theorem X_mul_inversePolynomial {g M : ℝ} (hg : 0 < g) (h : g < M) (N : ℕ) :
    X * inversePolynomial g M N = 1 - residual g M N := by
  have hz : (1 - residual g M N).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, residual_eval_zero hg h, sub_self]
  have he := X_mul_divX_add (1 - residual g M N)
  rw [hz, C_0, add_zero] at he
  exact he

private theorem two_mul_le_log_ratio {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    2*r ≤ Real.log ((1+r)/(1-r)) := by
  let F (x : ℝ) := Real.log (1+x) - Real.log (1-x) - 2*x
  have hd (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
      HasDerivAt F ((1+x)⁻¹+(1-x)⁻¹-2) x := by
    have hp : 0 < 1+x := by linarith [hx.1]
    have hm : 0 < 1-x := by linarith [hx.2]
    have hp' := ((hasDerivAt_id x).const_add 1).log hp.ne'
    have hm' := ((hasDerivAt_id x).const_sub 1).log hm.ne'
    have hd := (hp'.sub hm').sub ((hasDerivAt_id x).const_mul 2)
    simp only [id_eq] at hd
    have he : ((fun y : ℝ => Real.log (1+y)) - (fun y => Real.log (1-y)) -
        (fun y => 2*y)) = F := rfl
    rw [he] at hd
    simpa [div_eq_mul_inv] using hd
  have hsub : interior (Set.Ico (0:ℝ) 1) ⊆ Set.Ico 0 1 := interior_subset
  have hmono : MonotoneOn F (Set.Ico (0:ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hsub hx)).differentiableAt.differentiableWithinAt) (fun x hx => by
        rw [(hd x (hsub hx)).deriv]
        obtain ⟨hx0,hx1⟩ := hsub hx
        have hprod : 0 < (1+x)*(1-x) := mul_pos (by linarith) (by linarith)
        have he : (1+x)⁻¹+(1-x)⁻¹-2 = (2*x^2)/((1+x)*(1-x)) := by
          field_simp [show 1+x ≠ 0 by linarith, show 1-x ≠ 0 by linarith]
          ring
        rw [he]
        exact div_nonneg (by positivity) hprod.le)
  have hh := hmono (show (0:ℝ) ∈ Set.Ico 0 1 by norm_num) ⟨hr,hr'⟩ hr
  rw [show F 0 = 0 by simp [F]] at hh
  rw [Real.log_div (by linarith : 1+r ≠ 0) (by linarith : 1-r ≠ 0)]
  exact sub_nonneg.mp hh

private theorem denominator_ge_exp {g M : ℝ} (hg : 0 < g) (h : g < M) (N : ℕ) :
    Real.exp (2*N*Real.sqrt (g/M))/2 ≤ (T ℝ N).eval ((M+g)/(M-g)) := by
  have hM : 0 < M := hg.trans h
  let r := Real.sqrt (g/M)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = g/M := Real.sq_sqrt (div_nonneg hg.le hM.le)
  have hr1 : r < 1 := by
    apply (sq_lt_sq₀ hr (by norm_num)).mp
    rw [hr2, one_pow]
    exact (div_lt_one₀ hM).mpr h
  let t := Real.log ((1+r)/(1-r))
  have hq : 0 < (1+r)/(1-r) := div_pos (by linarith) (by linarith)
  have hc : Real.cosh t = (M+g)/(M-g) := by
    rw [Real.cosh_eq, Real.exp_neg, show Real.exp t = (1+r)/(1-r) from Real.exp_log hq]
    have h1 : 0 < 1+r := by linarith
    have h2 : 0 < 1-r := by linarith
    have h3 : 0 < M-g := sub_pos.mpr h
    have he := (eq_div_iff hM.ne').mp hr2
    field_simp [h1.ne', h2.ne', h3.ne']
    nlinarith only [he]
  rw [← hc, T_real_cosh, Real.cosh_eq]
  have ht := two_mul_le_log_ratio hr hr1
  have he : Real.exp (2*N*r) ≤ Real.exp ((N:ℝ)*t) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)])
  push_cast
  exact div_le_div_of_nonneg_right (he.trans (le_add_of_nonneg_right (Real.exp_pos _).le)) (by norm_num)

/-- Scalar Chebyshev residual on the entire admissible spectral interval. -/
theorem abs_residual_eval_le {g M x : ℝ} (hg : 0 < g) (h : g < M)
    (hx : g ≤ x) (hx' : x ≤ M) (N : ℕ) :
    |(residual g M N).eval x| ≤ 2*Real.exp (-(2*N*Real.sqrt (g/M))) := by
  let D := (T ℝ N).eval ((M+g)/(M-g))
  have hD : 0 < D := zero_lt_one.trans_le (one_le_eval_T_real _ (one_le_center hg h))
  rw [residual, eval_mul, eval_C, eval_comp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hD.le)]
  apply (mul_le_mul_of_nonneg_left (abs_eval_T_real_le_one _ (intervalMap_eval_abs_le_one h hx hx'))
    (inv_nonneg.mpr hD.le)).trans
  rw [mul_one, Real.exp_neg]
  have he : 0 < Real.exp (2*N*Real.sqrt (g/M))/2 := by positivity
  have hi := inv_anti₀ he (denominator_ge_exp hg h N)
  exact hi.trans_eq (by ring)

private theorem abs_residual_eval_le_one {g M x : ℝ} (hg : 0 < g) (h : g < M)
    (hx : g ≤ x) (hx' : x ≤ M) (N : ℕ) : |(residual g M N).eval x| ≤ 1 := by
  let D := (T ℝ N).eval ((M+g)/(M-g))
  have hD : 1 ≤ D := one_le_eval_T_real _ (one_le_center hg h)
  have hp := zero_lt_one.trans_le hD
  rw [residual, eval_mul, eval_C, eval_comp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (mul_le_mul_of_nonneg_left (abs_eval_T_real_le_one _ (intervalMap_eval_abs_le_one h hx hx'))
    (inv_nonneg.mpr hp.le)).trans ?_
  rw [mul_one, inv_le_one₀ hp]
  exact hD

theorem abs_inversePolynomial_eval_le {g M x : ℝ} (hg : 0 < g) (h : g < M)
    (hx : g ≤ x) (hx' : x ≤ M) (N : ℕ) : |(inversePolynomial g M N).eval x| ≤ 2/g := by
  have hp := hg.trans_le hx
  have he := congrArg (fun p : ℝ[X] => p.eval x) (X_mul_inversePolynomial hg h N)
  simp only [eval_mul, eval_X, eval_sub, eval_one] at he
  have hr := abs_residual_eval_le_one hg h hx hx' N
  have hbound : |(inversePolynomial g M N).eval x| ≤ 2/x := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ = |x * (inversePolynomial g M N).eval x| := by rw [abs_mul, abs_of_pos hp, mul_comm]
      _ ≤ _ := by
        rw [he]
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  exact hbound.trans (div_le_div_of_nonneg_left (by norm_num) hg hx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem norm_aeval_of_eval_bound (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {g M C₀ : ℝ}
    (hlo : ∀ v : ι → ℂ, g * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, quadratic H v ≤ M * (∑ i, ‖v i‖ ^ 2))
    (p : ℝ[X]) (hC : 0 ≤ C₀) (hP : ∀ x, g ≤ x → x ≤ M → |p.eval x| ≤ C₀) :
    ‖aeval H p‖ ≤ C₀ := by
  rw [← cfc_polynomial _ H hH.isSelfAdjoint, hH.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  simpa only [Function.comp_apply, RCLike.norm_ofReal] using
    hP _ (eigenvalues_bounds H hH hlo hhi i).1 (eigenvalues_bounds H hH hlo hhi i).2

/-- The operator residual inherits the scalar bound with no dimension factor. -/
theorem norm_residual_aeval_le (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {g M : ℝ}
    (hg : 0 < g) (h : g < M)
    (hlo : ∀ v : ι → ℂ, g * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, quadratic H v ≤ M * (∑ i, ‖v i‖ ^ 2)) (N : ℕ) :
    ‖aeval H (residual g M N)‖ ≤ 2*Real.exp (-(2*N*Real.sqrt (g/M))) :=
  norm_aeval_of_eval_bound H hH hlo hhi _ (by positivity)
    (fun _ hx hx' => abs_residual_eval_le hg h hx hx' N)

/-- The inverse polynomial has norm at most twice the inverse lower rate. -/
theorem norm_inversePolynomial_aeval_le (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {g M : ℝ}
    (hg : 0 < g) (h : g < M)
    (hlo : ∀ v : ι → ℂ, g * (∑ i, ‖v i‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, quadratic H v ≤ M * (∑ i, ‖v i‖ ^ 2)) (N : ℕ) :
    ‖aeval H (inversePolynomial g M N)‖ ≤ 2/g :=
  norm_aeval_of_eval_bound H hH hlo hhi _ (by positivity)
    (fun _ hx hx' => abs_inversePolynomial_eval_le hg h hx hx' N)

/-- Multiplication by the inverse polynomial leaves precisely its residual. -/
theorem mul_aeval_inversePolynomial (H : Matrix ι ι ℂ) {g M : ℝ}
    (hg : 0 < g) (h : g < M) (N : ℕ) :
    H * aeval H (inversePolynomial g M N) = 1 - aeval H (residual g M N) := by
  simpa only [map_mul, map_one, map_sub, aeval_X] using
    congrArg (aeval H) (X_mul_inversePolynomial hg h N)

/-- The exact inverse is the inverse polynomial followed by the summable
powers of its residual. -/
theorem inv_eq_polynomial_mul_tsum (H : Matrix ι ι ℂ) (hdet : IsUnit H.det) {g M : ℝ}
    (hg : 0 < g) (h : g < M) (N : ℕ) (hR : ‖aeval H (residual g M N)‖ < 1) :
    H⁻¹ = aeval H (inversePolynomial g M N) * ∑' m : ℕ, (aeval H (residual g M N)) ^ m := by
  let R := aeval H (residual g M N)
  let L := aeval H (inversePolynomial g M N)
  have hr : H * (L * ∑' m : ℕ, R^m) = 1 := by
    rw [← mul_assoc, mul_aeval_inversePolynomial H hg h N]
    exact mul_neg_geom_series R hR
  calc
    H⁻¹ = H⁻¹ * (H * (L * ∑' m : ℕ, R^m)) := by rw [hr, mul_one]
    _ = L * ∑' m : ℕ, R^m := Matrix.nonsing_inv_mul_cancel_left _ _ hdet

section Geometry

variable [PseudoMetricSpace ι]

/-- All coefficients of a degree-`N` polynomial at a row are determined
by the matrix rows within `N` propagation steps. -/
theorem polynomial_row_eq_of_local_rows (A B : Matrix ι ι ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hA : FiniteRange A R) (i : ι) (N : ℕ)
    (he : ∀ x, dist i x ≤ (N:ℝ)*R → ∀ y, A x y = B x y)
    (p : ℝ[X]) (hp : p.natDegree ≤ N) (j : ι) : (aeval A p) i j = (aeval B p) i j := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply sum_congr rfl
  intro k hk
  rw [pow_row_eq_of_local_rows A B hR hA i N he k (Nat.le_of_lt_succ (mem_range.mp hk)) j]

/-- A polynomial of a padded matrix reads the actual matrix and mask
rows in the propagation neighborhood. Both can vary between inputs. -/
theorem polynomial_pad_row_eq_of_local_data (s t : Finset ι) (A B : Matrix ι ι ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hA : FiniteRange A R) (hB : FiniteRange B R) (i : ι) (N : ℕ)
    (hbits : ∀ x, dist i x ≤ ((N:ℝ)+1)*R → (x ∈ s ↔ x ∈ t))
    (hdata : ∀ x, dist i x ≤ (N:ℝ)*R → ∀ y, dist x y ≤ R → A x y = B x y)
    (p : ℝ[X]) (hp : p.natDegree ≤ N) (j : ι) :
    (aeval (pad s A) p) i j = (aeval (pad t B) p) i j := by
  apply polynomial_row_eq_of_local_rows _ _ hR (pad_finiteRange s hR hA) i N _ p hp j
  intro x hx y
  by_cases hy : dist x y ≤ R
  · have hx' : dist i x ≤ ((N:ℝ)+1)*R := by linarith
    have hy' : dist i y ≤ ((N:ℝ)+1)*R := (dist_triangle i x y).trans (by linarith)
    simp only [pad, hbits x hx', hbits y hy', hdata x hx y hy]
  · rw [pad_finiteRange s hR hA _ _ (lt_of_not_ge hy), pad_finiteRange t hR hB _ _ (lt_of_not_ge hy)]

/-- Finite-range multiplication bounds the radius of every matrix word
that contributes to the polynomial. -/
theorem finiteRange_aeval (A : Matrix ι ι ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hA : FiniteRange A R) (p : ℝ[X]) (N : ℕ)
    (hp : p.natDegree ≤ N) : FiniteRange (aeval A p) ((N:ℝ)*R) := by
  intro i j hij
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply sum_eq_zero
  intro k hk
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
  rw [finiteRange_pow hA k i j ((mul_le_mul_of_nonneg_right hkN hR).trans_lt hij), smul_zero]

end Geometry

end Mettapedia.ProbabilityTheory.FiniteRangeChebyshev
