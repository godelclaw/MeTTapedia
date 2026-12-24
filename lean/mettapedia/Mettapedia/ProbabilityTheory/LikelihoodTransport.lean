import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transport of Fisher information through an integral

A probability of an observed outcome is the integral of a positive
likelihood. Its derivative can have contributions from multiple rows
of an intermediate kernel. Their root mean square costs add before
squaring. This keeps the column mass of a spatial averaging map in
the bound, independently of the size of the outcome alphabet.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset

namespace Mettapedia.ProbabilityTheory.LikelihoodTransport

variable {X E ι α : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single positive likelihood. No probability normalization is needed. -/
theorem mixture {p : X → ℝ} {w : X → E}
    (hp : ∀ᵐ x ∂μ, 0 < p x) (hi : Integrable p μ)
    (hw : Integrable w μ)
    (hc : Integrable (fun x ↦ ‖w x‖^2 / p x) μ) :
    ‖∫ x, w x ∂μ‖^2 / (∫ x, p x ∂μ) ≤ ∫ x, ‖w x‖^2 / p x ∂μ := by
  let t := ‖∫ x, w x ∂μ‖ / (∫ x, p x ∂μ)
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) (integral_nonneg_of_ae
    (hp.mono fun _ hx ↦ hx.le))
  calc
    _ = 2*t*‖∫ x, w x ∂μ‖ - t^2*(∫ x, p x ∂μ) := by
      unfold t
      by_cases h : (∫ x, p x ∂μ) = 0
      · simp [h]
      field_simp
      ring
    _ ≤ 2*t*(∫ x, ‖w x‖ ∂μ) - t^2*(∫ x, p x ∂μ) := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ = ∫ x, 2*t*‖w x‖ - t^2*p x ∂μ := by
      rw [integral_sub (hw.norm.const_mul _) (hi.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := integral_mono_ae ((hw.norm.const_mul _).sub (hi.const_mul _)) hc (by
      filter_upwards [hp] with x hx
      exact (le_div_iff₀ hx).mpr (by nlinarith only [sq_nonneg (‖w x‖ - t*p x)]))

variable [Fintype α] [Fintype ι]

omit [NormedSpace ℝ E] in
/-- Add rows without a factor for the number of rows or outcomes. -/
theorem add_rows {p : α → ℝ} {w : ι → α → E} {b : ι → ℝ}
    (hp : ∀ y, 0 < p y) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, ∑ y, ‖w i y‖^2 / p y ≤ (b i)^2) :
    ∑ y, ‖∑ i, w i y‖^2 / p y ≤ (∑ i, b i)^2 := by
  let t (y : α) := ‖∑ i, w i y‖ / p y
  let J := ∑ y, t y ^ 2 * p y
  have ht (y) : 0 ≤ t y := div_nonneg (norm_nonneg _) (hp y).le
  have hJ : 0 ≤ J := sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (hp y).le
  have hrow (i) : ∑ y, t y * ‖w i y‖ ≤ Real.sqrt J * b i := by
    have H := sum_mul_sq_le_sq_mul_sq univ (fun y ↦ t y * Real.sqrt (p y))
      (fun y ↦ ‖w i y‖ / Real.sqrt (p y))
    have h₁ (y) : (t y * Real.sqrt (p y)) * (‖w i y‖ / Real.sqrt (p y)) =
        t y * ‖w i y‖ := by
      have hh := Real.sqrt_pos.mpr (hp y)
      field_simp
    simp_rw [h₁, mul_pow, div_pow, fun y ↦ Real.sq_sqrt (hp y).le] at H
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hb i))
    rw [mul_pow, Real.sq_sqrt hJ]
    exact H.trans (mul_le_mul_of_nonneg_left (hc i) hJ)
  have hs : J ≤ Real.sqrt J * ∑ i, b i := by
    calc
      _ = ∑ y, t y * ‖∑ i, w i y‖ := by
        apply sum_congr rfl
        intro y _
        unfold t
        have := hp y
        field_simp
      _ ≤ ∑ y, t y * ∑ i, ‖w i y‖ := sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (ht y)
      _ = ∑ i, ∑ y, t y * ‖w i y‖ := by simp_rw [mul_sum]; exact sum_comm
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun i _ ↦ hrow i
  calc
    _ = J := by
      apply sum_congr rfl
      intro y _
      unfold t
      have := hp y
      field_simp
    _ ≤ _ := by nlinarith only [Real.sq_sqrt hJ, hs, sq_nonneg (Real.sqrt J - ∑ i, b i)]

/-- Information of an experiment observed after the intermediate draw.
Each row can depend on the full draw and all the outcome likelihoods. -/
theorem propagate {p : α → X → ℝ} {w : ι → α → X → E} {b : ι → ℝ}
    (hp : ∀ y, ∀ᵐ x ∂μ, 0 < p y x)
    (hi : ∀ y, Integrable (p y) μ) (hm : ∀ y, 0 < ∫ x, p y x ∂μ)
    (hw : ∀ i y, Integrable (w i y) μ)
    (hc : ∀ i y, Integrable (fun x ↦ ‖w i y x‖^2 / p y x) μ)
    (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, (∫ x, ∑ y, ‖w i y x‖^2 / p y x ∂μ) ≤ (b i)^2) :
    ∑ y, ‖∫ x, ∑ i, w i y x ∂μ‖^2 / (∫ x, p y x ∂μ) ≤ (∑ i, b i)^2 := by
  simp_rw [fun y ↦ integral_finsetSum univ (fun i _ ↦ hw i y)]
  apply add_rows (w := fun i y ↦ ∫ x, w i y x ∂μ) hm hb
  intro i
  have hh := h i
  rw [integral_finsetSum _ (fun y _ ↦ hc i y)] at hh
  exact le_trans (sum_le_sum fun y _ ↦ mixture (hp y) (hi y) (hw i y) (hc i y)) hh

/-- An attenuated response through successive layers, counting backwards.
The product of one-step distortions costs the exponential of their sum.
Each additive error is discounted by the number of subsequent steps. -/
theorem iteration {g d e : ℕ → ℝ} {q : ℝ} (n : ℕ) (hq : 0 ≤ q)
    (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i < n, g (i+1) ≤ q * (1 + d i) * g i + e i) :
    g n ≤ Real.exp (∑ i ∈ range n, d i) *
      (q^n * g 0 + ∑ i ∈ range n, q^(n-1-i) * e i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := ih fun i hi ↦ h i (by omega)
    have hsum : (∑ i ∈ range (n+1), q^(n+1-1-i) * e i) =
        q * (∑ i ∈ range n, q^(n-1-i) * e i) + e n := by
      rw [sum_range_succ, mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n-i = (n-1-i)+1 by omega, pow_succ', mul_assoc]
    rw [hsum, sum_range_succ]
    have htop : 1 ≤ Real.exp ((∑ i ∈ range n, d i) + d n) :=
      Real.one_le_exp_iff.mpr (add_nonneg (sum_nonneg fun i _ ↦ hd i) (hd n))
    refine (h n (by omega)).trans ?_
    calc
      _ ≤ q * Real.exp (d n) *
           (Real.exp (∑ i ∈ range n, d i) *
             (q^n * g 0 + ∑ i ∈ range n, q^(n-1-i) * e i)) +
            Real.exp ((∑ i ∈ range n, d i) + d n) * e n := by
        apply add_le_add
        · apply mul_le_mul _ H (hg n) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (d n)]) hq
        · exact le_mul_of_one_le_left (he n) htop
      _ = _ := by rw [Real.exp_add, pow_succ]; ring

end Mettapedia.ProbabilityTheory.LikelihoodTransport
