import Mettapedia.ProbabilityTheory.FiniteRangeResolvent

/-!
# Local matrix series via the first exit of a walk

Retaining the columns of a set P kills a walk as soon as it leaves P.
A telescoping identity groups all walks by their first exit before any
absolute values are taken. Two diagonal weights can then be used on the
two sides of the exit. In particular a ball truncation gains an exponential
in its radius for every bounded coefficient list, independently of the size
of the matrix and of the range of a single step.
-/

set_option autoImplicit false
noncomputable section

open Finset Matrix
open scoped Matrix.Norms.L2Operator
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent

namespace Mettapedia.ProbabilityTheory.MatrixFirstExit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Retain just the columns with labels in P. -/
def inside (A : Matrix ι ι ℂ) (P : Finset ι) : Matrix ι ι ℂ :=
  A * diagonal (fun i ↦ if i ∈ P then 1 else 0)

@[simp] theorem inside_apply (A : Matrix ι ι ℂ) (P : Finset ι) (i j : ι) :
    inside A P i j = if j ∈ P then A i j else 0 := by
  simp [inside, mul_diagonal]

/-- Contribution of paths whose first exit occurs after exactly k steps
in P, with j more steps allowed after the exit. -/
def exits (A : Matrix ι ι ℂ) (P : Finset ι) (k j : ℕ) :=
  inside A P ^ k * (A - inside A P) * A ^ j

/-- Decomposition by the first exit, including a final exit at step n. -/
theorem first_exit (A : Matrix ι ι ℂ) (P : Finset ι) (n : ℕ) :
    A ^ n - inside A P ^ n = ∑ k ∈ range n, exits A P k (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, sum_range_succ]
    have h : (∑ k ∈ range n, exits A P k (n + 1 - 1 - k)) =
        (∑ k ∈ range n, exits A P k (n - 1 - k)) * A := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk' := mem_range.mp hk
      unfold exits
      rw [show n + 1 - 1 - k = n - 1 - k + 1 by omega, pow_succ, ← mul_assoc]
    rw [h, ← ih, show n + 1 - 1 - n = 0 by omega]
    simp only [exits, pow_zero, Matrix.mul_one, sub_mul, mul_sub]
    abel

/-- Conjugate from a row weight w to a column weight v. -/
def scale (w v : ι → ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  diagonal (fun i ↦ (w i)⁻¹) * A * diagonal v

variable {w v : ι → ℂ} {A : Matrix ι ι ℂ} {q δ : ℝ}

@[simp] theorem scale_apply (w v : ι → ℂ) (A : Matrix ι ι ℂ) (i j : ι) :
    scale w v A i j = (w i)⁻¹ * A i j * v j := by
  rw [scale, mul_diagonal, diagonal_mul]

theorem scale_mul {u : ι → ℂ} (hv : ∀ i, v i ≠ 0) (B C : Matrix ι ι ℂ) :
    scale w u (B * C) = scale w v B * scale v u C := by
  have he : diagonal v * diagonal (fun i ↦ (v i)⁻¹) = (1 : Matrix ι ι ℂ) := by
    rw [diagonal_mul_diagonal]
    exact (congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hv i))).trans diagonal_one
  simp only [scale, ← mul_assoc]
  rw [mul_assoc (_ * B) (diagonal v), he, Matrix.mul_one]

theorem scale_pow (hw : ∀ i, w i ≠ 0) (A : Matrix ι ι ℂ) (n : ℕ) :
    scale w w (A ^ n) = scale w w A ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    ext i j
    by_cases h : i = j
    · subst j
      simp [hw]
    · simp [one_apply, h]
  | succ n ih => rw [pow_succ, scale_mul hw, ih, pow_succ]

variable {P : Finset ι}

theorem inside_bound (hA : ‖scale w w A‖ ≤ q) (P : Finset ι) :
    ‖scale w w (inside A P)‖ ≤ q := by
  have he : scale w w (inside A P) = inside (scale w w A) P := by
    ext i j
    by_cases h : j ∈ P <;> simp [h]
  rw [he, inside]
  refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _)).trans (le_trans (mul_one _).le hA))
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    by_cases h : i ∈ P <;> simp [h]

theorem outside_bound (hw : ∀ i, w i ≠ 0) (hA : ‖scale w w A‖ ≤ q) (hd : 0 ≤ δ)
    (hcut : ∀ i ∉ P, ‖v i / w i‖ ≤ δ) : ‖scale w v (A - inside A P)‖ ≤ q * δ := by
  let d := fun i ↦ if i ∈ P then 0 else v i / w i
  have he : scale w v (A - inside A P) = scale w w A * diagonal d := by
    ext i j
    rw [mul_diagonal]
    by_cases h : j ∈ P
    · simp [d, h]
    · simp [d, h, ← mul_div_assoc]
      rw [mul_right_comm _ (w j) (v j), mul_div_cancel_right₀ _ (hw j)]
  rw [he]
  refine (norm_mul_le ..).trans (mul_le_mul hA ?_ (norm_nonneg _) ((norm_nonneg _).trans hA))
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hd).mpr fun i ↦ ?_
  by_cases h : i ∈ P
  · simpa [d, h] using hd
  · simpa [d, h] using hcut i h

variable [Nonempty ι]

theorem exit_bound (hw : ∀ i, w i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : ‖scale w w A‖ ≤ q) (hb : ‖scale v v A‖ ≤ q) (hd : 0 ≤ δ)
    (hcut : ∀ i ∉ P, ‖v i / w i‖ ≤ δ) (k j : ℕ) :
    ‖scale w v (exits A P k j)‖ ≤ q ^ (k + 1 + j) * δ := by
  have hq := (norm_nonneg _).trans ha
  have hp {M : Matrix ι ι ℂ} (h : ‖M‖ ≤ q) (n : ℕ) : ‖M ^ n‖ ≤ q ^ n :=
    (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
  rw [exits, scale_mul hv, scale_mul hw, scale_pow hw, scale_pow hv, pow_add, pow_succ]
  calc
    _ ≤ q^k * (q * δ) * q^j := by
      refine (norm_mul_le ..).trans (mul_le_mul ?_ (hp hb j) (norm_nonneg _) (by positivity))
      exact (norm_mul_le ..).trans (mul_le_mul (hp (inside_bound ha P) k)
        (outside_bound hw ha hd hcut) (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem power_bound (hw : ∀ i, w i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : ‖scale w w A‖ ≤ q) (hb : ‖scale v v A‖ ≤ q) (hd : 0 ≤ δ)
    (hcut : ∀ i ∉ P, ‖v i / w i‖ ≤ δ) (n : ℕ) :
    ‖scale w v (A ^ n - inside A P ^ n)‖ ≤ n * q ^ n * δ := by
  rw [first_exit, scale, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _k ∈ range n, q ^ n * δ := by
      refine sum_le_sum fun k hk ↦ ?_
      have := mem_range.mp hk
      simpa only [scale, show k + 1 + (n - 1 - k) = n by omega]
        using exit_bound hw hv ha hb hd hcut k (n - 1 - k)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- An absolutely summable matrix error for any bounded coefficient series.
The two weight systems may depend on the center of the truncation. -/
theorem series_bound (hw : ∀ i, w i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : ‖scale w w A‖ ≤ q) (hb : ‖scale v v A‖ ≤ q) (hq : q < 1)
    (hd : 0 ≤ δ) (hcut : ∀ i ∉ P, ‖v i / w i‖ ≤ δ)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    let b := fun n : ℕ ↦ c n • scale w v (A^n - inside A P ^ n)
    Summable b ∧ (∑' n, ‖b n‖) ≤ q / (1 - q) ^ 2 * δ := by
  intro b
  have hn := (norm_nonneg _).trans ha
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := q) (by rwa [Real.norm_eq_abs, abs_of_nonneg hn])).mul_right δ
  have h (n : ℕ) : ‖b n‖ ≤ n * q^n * δ := by
    dsimp only [b]
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans
      (power_bound hw hv ha hb hd hcut n)
  have he := hg.summable.of_norm_bounded h
  exact ⟨he, (he.norm.tsum_le_tsum h hg.summable).trans hg.tsum_eq.le⟩

/-- Exponential distance weights for a prescribed center. -/
def weight (d : ι → ℝ) (i : ι) : ℂ := ↑(Real.exp (d i))

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
@[simp] theorem weight_norm (d : ι → ℝ) (i : ι) :
    ‖weight d i‖ = Real.exp (d i) := by
  rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem weight_ne (d : ι → ℝ) (i : ι) : weight d i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [weight_norm]; exact (Real.exp_pos _).ne')

/-- Bound with the exit column prescribed. This estimate sums over all
histories before the exit, with signs retained. -/
theorem exit_column (d : ι → ℝ) (i j : ι) (hi : d i = 0)
    (ha : ‖scale (weight d) (weight d) A‖ ≤ q) (P : Finset ι) (k : ℕ) :
    ‖(inside A P ^ k * (A - inside A P)) i j‖ ≤
      q ^ (k + 1) * Real.exp (-d j) := by
  have H := (entry_norm_le _ i j).trans (exit_bound (weight_ne _) (weight_ne _) ha ha
    zero_le_one (P := P) (fun u _ ↦ by rw [div_self (weight_ne d u), norm_one]) k 0)
  rw [exits, pow_zero, Matrix.mul_one, scale_apply, norm_mul, norm_mul, norm_inv,
    weight_norm, weight_norm, hi, Real.exp_zero, inv_one, one_mul, add_zero, mul_one] at H
  rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]

/-- The error of restricting to a ball gains an exponential both in the
radius and in the displacement of the column, including the diagonal.
Here d already incorporates the spatial decay rate. -/
theorem local_error (d : ι → ℝ) (i j : ι) (hi : d i = 0)
    (ha : ‖scale (weight (2 • d)) (weight (2 • d)) A‖ ≤ q)
    (hb : ‖scale (weight d) (weight d) A‖ ≤ q) (hq : q < 1)
    {r : ℝ} (hP : ∀ k ∉ P, r ≤ d k) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    let b := fun n : ℕ ↦ c n * ((A ^ n) i j - (inside A P ^ n) i j)
    Summable b ∧ (∑' n, ‖b n‖) ≤ q / (1 - q) ^ 2 * Real.exp (-r - d j) := by
  intro b
  have hd : ∀ k ∉ P, ‖weight d k / weight (2 • d) k‖ ≤ Real.exp (-r) := by
    intro k hk
    rw [norm_div, weight_norm, weight_norm, ← Real.exp_sub, Real.exp_le_exp,
      Pi.smul_apply, two_smul]
    linarith [hP k hk]
  let E := fun n : ℕ ↦ c n • scale (weight (2 • d)) (weight d)
    (A^n - inside A P ^ n)
  obtain ⟨he, ht⟩ := series_bound (weight_ne _) (weight_ne _) ha hb hq
    (Real.exp_pos _).le hd hc
  have h (n : ℕ) : ‖b n‖ ≤ ‖E n‖ * Real.exp (-d j) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    have H := entry_norm_le (E n) i j
    rw [show E n = c n • _ from rfl, Matrix.smul_apply, smul_eq_mul, scale_apply,
      Matrix.sub_apply, norm_mul, norm_mul, norm_mul, norm_inv, weight_norm, weight_norm,
      Pi.smul_apply, two_smul, hi, add_zero, Real.exp_zero, inv_one, one_mul, ← mul_assoc] at H
    simpa only [b, norm_mul] using H
  have hm : Summable fun n ↦ ‖E n‖ * Real.exp (-d j) :=
    he.norm.mul_right _
  have hs : Summable b := hm.of_norm_bounded h
  refine ⟨hs, (hs.norm.tsum_le_tsum h hm).trans ?_⟩
  rw [tsum_mul_right, sub_eq_add_neg (-r), Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le

end Mettapedia.ProbabilityTheory.MatrixFirstExit
