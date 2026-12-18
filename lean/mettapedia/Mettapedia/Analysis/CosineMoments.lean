import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Taylor summability for a positive cosine transform

For a discrete positive measure with all polynomial moments finite, the
absolute sum of the even Taylor terms at a given radius is finite exactly
when the measure integrates the hyperbolic cosine at that radius. This
detects failure of analyticity even when every individual frequency gives
an entire function.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.Analysis.CosineMoments

variable {ι : Type*} (w a : ι → ℝ)

/-- The real part of the Fourier transform with angular frequencies `a`. -/
def transform (x : ℝ) : ℝ := ∑' i, w i * Real.cos (a i * x)

private def term (k : ℕ) (i : ι) (x : ℝ) :=
  w i * a i ^ k * iteratedDeriv k Real.cos (a i * x)

private lemma term_deriv (k : ℕ) (i : ι) (x : ℝ) :
    HasDerivAt (term w a k i) (term w a (k+1) i x) x := by
  have h := (Real.differentiable_iteratedDeriv_cos k (a i * x)).hasDerivAt
  have hd := (h.comp x ((hasDerivAt_id' x).const_mul (a i))).const_mul (w i * a i ^ k)
  simp only [term, iteratedDeriv_succ, pow_succ]
  convert hd using 1
  all_goals first | rfl | ring

variable {w a}
variable (hw : ∀ i, 0 ≤ w i) (hm : ∀ k : ℕ, Summable fun i => w i * |a i| ^ k)
include hw

private lemma term_bound (a : ι → ℝ) (k : ℕ) (i : ι) (x : ℝ) :
    ‖term w a k i x‖ ≤ w i * |a i| ^ k := by
  rw [term, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw i), abs_pow]
  exact mul_le_of_le_one_right (mul_nonneg (hw i) (by positivity))
    (Real.abs_iteratedDeriv_cos_le_one k _)

include hm

private lemma term_series_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑' i, term w a k i y) (∑' i, term w a (k+1) i x) x := by
  have hs : Summable fun i => term w a k i 0 :=
    .of_norm_bounded (hm k) (fun i => term_bound hw a k i 0)
  exact hasDerivAt_tsum (hm (k+1)) (term_deriv w a k) (term_bound hw a (k+1)) hs x

theorem iterated_transform (k : ℕ) :
    iteratedDeriv k (transform w a) =
      fun x => ∑' i, w i * a i ^ k * iteratedDeriv k Real.cos (a i * x) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    exact (term_series_deriv hw hm k x).deriv

theorem smooth : ContDiff ℝ (↑(⊤ : ENat)) (transform w a) := by
  have h (k : ℕ) : Differentiable ℝ (iteratedDeriv k (transform w a)) := by
    rw [iterated_transform hw hm]
    exact fun x => (term_series_deriv hw hm k x).differentiableAt
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun k _ => (h k).continuous, fun k _ => h k⟩

theorem even_moment (k : ℕ) :
    |iteratedDeriv (2*k) (transform w a) 0| = ∑' i, w i * |a i| ^ (2*k) := by
  rw [iterated_transform hw hm]
  simp only [Real.iteratedDeriv_even_cos, Pi.mul_apply, Pi.pow_apply, mul_zero, Real.cos_zero,
    mul_one, Pi.neg_apply, Pi.one_apply]
  have h (i : ι) : a i ^ (2*k) = |a i| ^ (2*k) := (Even.pow_abs (even_two_mul k) _).symm
  simp_rw [h]
  rw [tsum_mul_right, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  exact abs_of_nonneg (tsum_nonneg fun i => mul_nonneg (hw i) (by positivity))

theorem even_summable_iff (r : ℝ) :
    (Summable fun k : ℕ =>
      |iteratedDeriv (2*k) (transform w a) 0| * r ^ (2*k) / (2*k).factorial) ↔
      Summable fun i => w i * Real.cosh (|a i| * r) := by
  let f : ℕ × ι → ℝ := fun z =>
    w z.2 * (|a z.2| * r) ^ (2*z.1) / (2*z.1).factorial
  have hn : 0 ≤ f := fun z =>
    div_nonneg (mul_nonneg (hw _) ((even_two_mul _).pow_nonneg _)) (by positivity)
  have hc (k : ℕ) : Summable fun i => f (k,i) := by
    refine (((hm (2*k)).mul_right (r^(2*k))).div_const (↑(2*k).factorial : ℝ)).congr ?_
    intro i
    simp [f, mul_pow, mul_assoc]
  have hr (i : ι) : HasSum (fun k => f (k,i)) (w i * Real.cosh (|a i| * r)) := by
    simpa only [f, mul_div_assoc] using (Real.hasSum_cosh (|a i| * r)).mul_left (w i)
  have he (k : ℕ) : |iteratedDeriv (2*k) (transform w a) 0| * r ^ (2*k) /
      (2*k).factorial = ∑' i, f (k,i) := by
    rw [even_moment hw hm, ← tsum_mul_right, ← tsum_div_const]
    apply tsum_congr
    intro i
    simp [f, mul_pow, mul_assoc]
  simp_rw [he]
  have h1 := summable_prod_of_nonneg hn
  have h2 := summable_prod_of_nonneg (f := f ∘ Prod.swap) (fun z => hn z.swap)
  have hg : Summable (f ∘ Prod.swap) ↔ Summable f :=
    (Equiv.prodComm _ _).summable_iff
  simp only [Function.comp_apply, Prod.swap_prod_mk] at h2
  rw [h1, h2, and_iff_right hc, and_iff_right (fun i => (hr i).summable)] at hg
  simpa only [fun i => (hr i).tsum_eq] using hg.symm

theorem exponential_moment (h : AnalyticAt ℝ (transform w a) 0) :
    ∃ r : ℝ, 0 < r ∧ Summable (fun i => w i * Real.exp (|a i| * r)) := by
  obtain ⟨r, hr, hs⟩ := h.hasFPowerSeriesAt.eventually_hasSum.exists_gt
  refine ⟨r, hr, ?_⟩
  have he := hs.summable.abs.comp_injective
    (show Function.Injective (fun n : ℕ => 2*n) from fun i j h => by dsimp at h; omega)
  have ht : Summable (fun i => w i * Real.cosh (|a i| * r)) := by
    apply (even_summable_iff hw hm _).mp
    refine he.congr ?_
    intro k
    simp only [Function.comp_apply, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, abs_mul, abs_div, abs_pow,
      abs_of_pos hr, Nat.abs_cast, ← mul_div_assoc, mul_comm]
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (Real.exp_pos _).le) ?_
    (ht.mul_right 2)
  intro i
  rw [Real.cosh_eq, mul_assoc, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (hw i)

end Mettapedia.Analysis.CosineMoments
