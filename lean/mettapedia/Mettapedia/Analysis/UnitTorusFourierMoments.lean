import Mettapedia.Analysis.PeriodicFourierLocalization
import Mettapedia.Analysis.UnitTorusTranslationEnergy
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Weighted Fourier energy on the unit torus

Bounds for derivatives of the real coordinate slices give weighted square
summability of the actual Fourier coefficients. Finite differences allow the
use of Parseval directly on continuous functions on the torus.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.UnitTorusFourierMoments

open scoped ContDiff Topology
open Finset Filter MeasureTheory UnitAddTorus
open FiniteDifferenceBounds PeriodicFourierLocalization UnitTorusFourierEnergy
open UnitTorusTranslationEnergy

variable {d : Type*} [Fintype d] [DecidableEq d]

local notation "T" => UnitAddTorus d

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def translateDifference (a : T) (f : T → ℂ) : ℕ → T → ℂ
  | 0 => f
  | n + 1 => fun x => translateDifference a f n (x + a) - translateDifference a f n x

omit [Fintype d] [DecidableEq d] in
private theorem continuous_translateDifference (a : T) {f : T → ℂ}
    (hf : Continuous f) (n : ℕ) : Continuous (translateDifference a f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.comp (continuous_id.add continuous_const)).sub ih

omit [DecidableEq d] in
private theorem coeff_translateDifference (a : T) {f : T → ℂ}
    (hf : Continuous f) (n : ℕ) (k : d → ℤ) :
    mFourierCoeff (translateDifference a f n) k = (mFourier k a - 1)^n * mFourierCoeff f k := by
  induction n with
  | zero => simp [translateDifference]
  | succ n ih =>
    have h := continuous_translateDifference a hf n
    have hs : Continuous (fun x => translateDifference a f n (x + a)) :=
      h.comp (continuous_id.add continuous_const)
    rw [translateDifference, mFourierCoeff_sub _ _ hs h, mFourierCoeff_translate, ih, pow_succ]
    ring

private def shift (i : d) (h : ℝ) : T :=
  fun j => (((Pi.single i (h / (2 * Real.pi)) : d → ℝ) j : ℝ) : UnitAddCircle)

private theorem shift_character (i : d) (h : ℝ) (k : d → ℤ) :
    mFourier k (shift i h) = Complex.exp ((h : ℂ) * ((k i : ℂ) * Complex.I)) := by
  unfold shift
  rw [mFourier_lift]
  have he : (∑ j, (k j : ℝ) * (Pi.single i (h / (2 * Real.pi)) : d → ℝ) j) =
      (k i : ℝ) * (h / (2 * Real.pi)) := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

omit [Fintype d] in
private theorem translateDifference_on_line (f : C(T, ℂ))
    (i : d) (p : d → ℝ) (h : ℝ) (n : ℕ) (x : ℝ) :
    translateDifference (shift i h) f n
        (fun j => ((Function.update p i x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      difference h (fun y => realLift f (Function.update p i y)) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : (fun j => ((Function.update p i x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) +
        shift i h = fun j => ((Function.update p i (x + h) j / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Pi.add_apply, shift, Function.update_self, Pi.single_eq_same]
        rw [← AddCircle.coe_add, ← add_div]
      · simp [shift, Pi.single_eq_of_ne hj, Function.update_of_ne hj]
    simp only [translateDifference, he, ih, difference]

omit [Fintype d] in
private theorem translateDifference_norm_le (f : C(T, ℂ)) (i : d) (n : ℕ) (M : ℝ)
    (hf : ∀ p : d → ℝ, ContDiff ℝ ∞ (fun x : ℝ => realLift f (Function.update p i x)))
    (hb : ∀ (p : d → ℝ) (x : ℝ),
      ‖iteratedDeriv n (fun y => realLift f (Function.update p i y)) x‖ ≤ M)
    (h : ℝ) (x : T) : ‖translateDifference (shift i h) f n x‖ ≤ |h|^n * M := by
  let p : d → ℝ := fun j => 2 * Real.pi * (AddCircle.equivIoc 1 0 (x j)).1
  have hp : (fun j => ((Function.update p i (p i) j / (2 * Real.pi) : ℝ) : UnitAddCircle)) = x := by
    rw [Function.update_eq_self]
    funext j
    have hdiv : p j / (2 * Real.pi) = (AddCircle.equivIoc 1 0 (x j)).1 := by
      dsimp [p]
      field_simp [Real.pi_ne_zero]
    rw [hdiv, AddCircle.coe_equivIoc]
  rw [← hp, translateDifference_on_line]
  exact difference_norm_le h n _ (hf p) M (hb p) (p i)

private theorem tendsto_character_difference (i : d) (k : d → ℤ) :
    Tendsto (fun h : ℝ => |h|⁻¹ * ‖mFourier k (shift i h) - 1‖)
      (𝓝[≠] 0) (𝓝 |(k i : ℝ)|) := by
  let a : ℂ := (k i : ℂ) * Complex.I
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (z * a)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const a).cexp
  have h := (hd.comp_ofReal (z := 0)).tendsto_slope_zero.norm
  simpa only [shift_character, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    norm_smul, Real.norm_eq_abs, abs_inv, a, norm_mul, Complex.norm_I, mul_one,
    ← Complex.ofReal_intCast, Complex.norm_real] using h

/-- Bounds on a coordinate derivative in real angular coordinates bound all
finite sums of the corresponding squared Fourier moments. -/
theorem sum_norm_mFourierCoeff_moment_le (f : C(T, ℂ)) (i : d) (n : ℕ) {M : ℝ}
    (hf : ∀ p : d → ℝ, ContDiff ℝ ∞ (fun x : ℝ => realLift f (Function.update p i x)))
    (hb : ∀ (p : d → ℝ) (x : ℝ),
      ‖iteratedDeriv n (fun y => realLift f (Function.update p i y)) x‖ ≤ M)
    (P : Finset (d → ℤ)) :
    (∑ k ∈ P, |(k i : ℝ)|^(2*n) * ‖mFourierCoeff f k‖^2) ≤ M^2 := by
  let u (h : ℝ) := ∑ k ∈ P, (|h|⁻¹ * ‖mFourier k (shift i h) - 1‖)^(2*n) *
    ‖mFourierCoeff f k‖^2
  have hu : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝 (∑ k ∈ P,
      |(k i : ℝ)|^(2*n) * ‖mFourierCoeff f k‖^2)) := by
    exact tendsto_finsetSum _ (fun k _ => ((tendsto_character_difference i k).pow _).mul_const _)
  apply le_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  let g := translateDifference (shift i h) f n
  have hg := continuous_translateDifference (shift i h) f.continuous n
  have hi : Integrable (fun x => ‖g x‖^2) :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : (∫ x, ‖g x‖^2) ≤ (|h|^n*M)^2 := by
    calc
      _ ≤ ∫ _x : T, (|h|^n*M)^2 := integral_mono hi (integrable_const _) (fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (translateDifference_norm_le f i n M hf hb h x) 2)
      _ = _ := by simp
  have hP := (sum_norm_mFourierCoeff_sq_le g
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) P).trans hi'
  have hc := mul_le_mul_of_nonneg_left hP (pow_nonneg (inv_nonneg.mpr (abs_nonneg h)) (2*n))
  calc
    u h = |h|⁻¹^(2*n) * ∑ k ∈ P, ‖mFourierCoeff g k‖^2 := by
      simp only [u, Finset.mul_sum, g, coeff_translateDifference _ f.continuous,
        norm_mul, norm_pow, mul_pow]
      apply sum_congr rfl
      intro k _
      rw [← pow_mul]
      ring
    _ ≤ |h|⁻¹^(2*n) * (|h|^n*M)^2 := hc
    _ = M^2 := by
      have ha : |h| ≠ 0 := abs_ne_zero.mpr hh'
      rw [mul_pow, ← pow_mul, mul_comm n 2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow,
        one_mul]

private theorem two_pow_mul_factorial_sq_le (n : ℕ) :
    (2 : ℝ)^n * (n.factorial : ℝ)^2 ≤ ((2*n).factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    push_cast
    calc
      _ = ((2 : ℝ)^n * (n.factorial : ℝ)^2) * (2 * ((n : ℝ)+1)^2) := by ring
      _ ≤ ((2*n).factorial : ℝ) * (2 * ((n : ℝ)+1)^2) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ ((2 : ℝ)*(n : ℝ)+1+1) * (2*(n : ℝ)+1) * ((2*n).factorial : ℝ) := by
        rw [mul_comm (↑((2*n).factorial) : ℝ)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = _ := by ring

/-- Exponentially weighted Bessel bound from uniform directional derivative
estimates. The derivative radius is measured in angular coordinates. -/
theorem sum_exp_norm_mFourierCoeff_sq_le (f : C(T, ℂ)) (i : d) {a r B : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ (4/3)*r)
    (hf : ∀ p : d → ℝ, ContDiff ℝ ∞ (fun x : ℝ => realLift f (Function.update p i x)))
    (hb : ∀ (p : d → ℝ) (n : ℕ) (x : ℝ),
      ‖iteratedDeriv n (fun y => realLift f (Function.update p i y)) x‖ ≤
        (n.factorial : ℝ)*B/r^n)
    (P : Finset (d → ℤ)) :
    (∑ k ∈ P, Real.exp (a * |(k i : ℝ)|) * ‖mFourierCoeff f k‖^2) ≤ 18*B^2 := by
  let g (n : ℕ) (k : d → ℤ) := (a * |(k i : ℝ)|)^(2*n) / ((2*n).factorial : ℝ) *
    ‖mFourierCoeff f k‖^2
  have hseries (k : d → ℤ) : HasSum (fun n => g n k)
      (Real.cosh (a * |(k i : ℝ)|) * ‖mFourierCoeff f k‖^2) :=
    (Real.hasSum_cosh _).mul_right _
  have hsum : HasSum (fun n => ∑ k ∈ P, g n k)
      (∑ k ∈ P, Real.cosh (a * |(k i : ℝ)|) * ‖mFourierCoeff f k‖^2) := by
    exact (tendsto_finsetSum P (fun k _ => hseries k)).congr'
      (Eventually.of_forall fun _ => sum_comm)
  have hgeo : HasSum (fun n : ℕ => B^2 * (8/9 : ℝ)^n) (B^2 * 9) := by
    simpa only [show (1-(8/9:ℝ))⁻¹ = 9 by norm_num] using
      (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(8/9 : ℝ)‖ < 1)).mul_left (B^2)
  have hterm (n : ℕ) : ∑ k ∈ P, g n k ≤ B^2*(8/9 : ℝ)^n := by
    have hp := sum_norm_mFourierCoeff_moment_le f i n hf (fun p x => hb p n x) P
    have hn : (0 : ℝ) < ((2*n).factorial : ℝ) := by positivity
    have hratio : a^2 ≤ (16/9)*r^2 := by
      have h := pow_le_pow_left₀ ha har 2
      nlinarith only [h]
    have ha' : a^(2*n) ≤ ((16/9)*r^2)^n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg a) hratio _
    calc
      _ = (a^(2*n) / ((2*n).factorial : ℝ)) *
          ∑ k ∈ P, |(k i : ℝ)|^(2*n) * ‖mFourierCoeff f k‖^2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        simp only [g, mul_pow]
        ring
      _ ≤ (a^(2*n) / ((2*n).factorial : ℝ)) * ((n.factorial : ℝ)*B/r^n)^2 :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ ((((16/9)*r^2)^n) / ((2*n).factorial : ℝ)) * ((n.factorial : ℝ)*B/r^n)^2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha' hn.le) (sq_nonneg _)
      _ = (((n.factorial : ℝ)^2 * 2^n) / ((2*n).factorial : ℝ)) * (B^2*(8/9 : ℝ)^n) := by
        rw [show (16/9 : ℝ) = 2*(8/9) by norm_num]
        simp only [mul_pow, div_pow]
        field_simp; ring
      _ ≤ _ := by
        refine mul_le_of_le_one_left (by positivity) ((div_le_one hn).mpr ?_)
        rw [mul_comm]
        exact two_pow_mul_factorial_sq_le n
  have hcosh := hsum.summable.tsum_le_tsum hterm hgeo.summable
  rw [hsum.tsum_eq, hgeo.tsum_eq] at hcosh
  calc
    _ ≤ ∑ k ∈ P, 2*(Real.cosh (a * |(k i : ℝ)|) * ‖mFourierCoeff f k‖^2) := by
      apply sum_le_sum
      intro k _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(a * |(k i : ℝ)|))]
    _ ≤ _ := by rw [← mul_sum]; linarith

end Mettapedia.Analysis.UnitTorusFourierMoments
