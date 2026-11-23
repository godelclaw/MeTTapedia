import Mettapedia.ProbabilityTheory.FiniteRangeLogDet
import Mettapedia.ProbabilityTheory.LocalizedResolvent

/-!
# Winding contributions to a marked matrix logarithm

A twist disappears from closed walks with zero winding. The remaining
walks have a length penalty. Interpolating their bound with the spectral
contraction sums the marked log series without a dimension factor.
-/

set_option autoImplicit false

noncomputable section

open Filter Finset Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator Topology

namespace Mettapedia.ProbabilityTheory.MatrixLogWinding

open LocalizedResolvent FiniteRangeResolvent

section Walk

variable {W : Type*}

/-- A phase that agrees with one on short walks changes only the
part of the weighted walk sum that can wind. -/
theorem norm_twisted_sum_sub_le (s : Finset W) (weight twist : W → ℂ)
    (length : W → ℝ) {a b L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlen : ∀ w ∈ s, 0 ≤ length w)
    (hshort : ∀ w ∈ s, length w < L → twist w = 1)
    (hphase : ∀ w ∈ s, ‖twist w‖ ≤ Real.exp (a * length w)) :
    ‖(∑ w ∈ s, weight w * twist w) - ∑ w ∈ s, weight w‖ ≤
      2 * Real.exp (-b * L) * ∑ w ∈ s, Real.exp ((a + b) * length w) * ‖weight w‖ := by
  simp only [← sum_sub_distrib, ← mul_sub_one]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  by_cases hs : length w < L
  · rw [hshort w hw hs, sub_self, mul_zero, norm_zero]
    positivity
  · have hlarge : L ≤ length w := le_of_not_gt hs
    have hexp : 1 ≤ Real.exp (a * length w) :=
      Real.one_le_exp (mul_nonneg ha (hlen w hw))
    have hdiff : ‖twist w - 1‖ ≤ 2 * Real.exp (a * length w) := by
      have h := (norm_sub_le (twist w) (1 : ℂ)).trans
        (add_le_add (hphase w hw) le_rfl)
      rw [norm_one] at h
      rw [two_mul]
      exact h.trans (add_le_add le_rfl hexp)
    have hr : a * length w ≤ -b * L + (a + b) * length w := by
      nlinarith only [mul_le_mul_of_nonneg_left hlarge hb]
    calc
      _ = ‖weight w‖ * ‖twist w - 1‖ := norm_mul _ _
      _ ≤ ‖weight w‖ * (2 * Real.exp (a * length w)) :=
        mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
      _ ≤ ‖weight w‖ * (2 * Real.exp (-b * L + (a + b) * length w)) := by
        gcongr
      _ = _ := by rw [Real.exp_add]; ring

end Walk

section Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The negative of the nonconstant log series at one diagonal mark.
For a positive Hermitian `H`, the normalized argument is `1 - H / M`. -/
def diagonalSeries (P : Matrix ι ι ℂ) (i : ι) : ℂ :=
  ∑' k : ℕ, (P ^ (k + 1)) i i / (k + 1 : ℂ)

private lemma divided_norm_le (z : ℂ) (k : ℕ) : ‖z / (k + 1 : ℂ)‖ ≤ ‖z‖ := by
  rw [show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by norm_cast, norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos k)

private lemma summable_diagonalSeries {P : Matrix ι ι ℂ} {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hP : ‖P‖ ≤ q) (i : ι) :
    Summable (fun k : ℕ => (P ^ (k + 1)) i i / (k + 1 : ℂ)) := by
  let _ : Nonempty ι := ⟨i⟩
  refine (summable_geometric_of_lt_one hq hq1).of_norm_bounded (fun k => ?_)
  calc
    _ ≤ ‖(P ^ (k + 1)) i i‖ := divided_norm_le _ _
    _ ≤ q ^ (k + 1) := (entry_norm_le _ _ _).trans
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg P) hP _))
    _ ≤ q ^ k := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq _) hq1.le

private lemma interpolate_difference {x q A d : ℝ} (k : ℕ)
    (hq : 0 < q) (hq1 : q < 1) (hA : 1 ≤ A)
    (hsmall : x ≤ 2 * q ^ k) (hwind : x ≤ 2 * A ^ k * Real.exp (-d)) :
    x ≤ 2 * Real.exp (-(decayFraction q A * d)) * (Real.exp (Real.log q / 2)) ^ k := by
  have hx : x / 2 ≤ Real.exp ((k : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    linarith only [hsmall]
  have hy : x / 2 ≤ Real.exp ((k : ℝ) * Real.log A - d) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith : 0 < A)]
    linarith only [hwind]
  have hθ := decayFraction_pos hq hq1 hA
  have hθ1 := decayFraction_le_half hq hq1 hA
  have hh := exp_interpolate hx hy hθ.le (by linarith : decayFraction q A ≤ 1)
  have ht : decayFraction q A * (Real.log A - Real.log q) = -Real.log q / 2 := by
    have hd : 0 < Real.log A - Real.log q := by
      linarith [Real.log_neg hq hq1, Real.log_nonneg hA]
    unfold decayFraction
    field_simp [hd.ne']
  have heq : (1 - decayFraction q A) * ((k : ℝ) * Real.log q) +
      decayFraction q A * ((k : ℝ) * Real.log A - d) =
      -(decayFraction q A * d) + (k : ℝ) * (Real.log q / 2) := by
    nlinarith only [congrArg (fun z : ℝ => (k : ℝ) * z) ht]
  rw [heq, Real.exp_add, Real.exp_nat_mul] at hh
  linarith only [hh]

/-- A winding tail on powers and a norm contraction give an
exponentially small change of the complete diagonal log series. -/
theorem diagonalSeries_sub_le (P Q : Matrix ι ι ℂ) (i : ι) {q A d : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hA : 1 ≤ A)
    (hP : ‖P‖ ≤ q) (hQ : ‖Q‖ ≤ q)
    (hwind : ∀ k : ℕ,
      ‖(P ^ k) i i - (Q ^ k) i i‖ ≤ 2 * A ^ k * Real.exp (-d)) :
    ‖diagonalSeries P i - diagonalSeries Q i‖ ≤
      (2 * Real.exp (-(decayFraction q A * d))) /
        (1 - Real.exp (Real.log q / 2)) := by
  let _ : Nonempty ι := ⟨i⟩
  let r := Real.exp (Real.log q / 2)
  let c := 2 * Real.exp (-(decayFraction q A * d))
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.log_neg hq hq1])
  have hgeom : HasSum (fun k : ℕ => c * r ^ k) (c / (1 - r)) := by
    have h := (summable_geometric_of_lt_one hr hr1).hasSum.mul_left c
    rw [tsum_geometric_of_lt_one hr hr1] at h
    simpa only [div_eq_mul_inv] using h
  unfold diagonalSeries
  rw [← (summable_diagonalSeries hq.le hq1 hP i).tsum_sub
    (summable_diagonalSeries hq.le hq1 hQ i)]
  apply tsum_of_norm_bounded hgeom
  intro k
  rw [← sub_div]
  have hterm (T : Matrix ι ι ℂ) (hT : ‖T‖ ≤ q) :
      ‖(T ^ (k + 1)) i i‖ ≤ q ^ (k + 1) :=
    (entry_norm_le _ _ _).trans
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg T) hT _))
  have hsmall : ‖(P ^ (k + 1)) i i - (Q ^ (k + 1)) i i‖ ≤ 2 * q ^ (k + 1) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hterm P hP) (hterm Q hQ))
  calc
    _ ≤ ‖(P ^ (k + 1)) i i - (Q ^ (k + 1)) i i‖ := divided_norm_le _ _
    _ ≤ c * r ^ (k + 1) := interpolate_difference _ hq hq1 hA hsmall (hwind _)
    _ ≤ c * r ^ k := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hr _) hr1.le)
        (by dsimp [c]; positivity)

open FiniteRangeLogDet GaussianQuadraticElimination in
/-- The complete marked series agrees with the diagonal of the matrix logarithm. -/
theorem log_diagonal_eq (H : Matrix ι ι ℂ) (hH : H.PosDef) (i : ι) {γ M : ℝ}
    (hγ : 0 < γ) (hM : γ < M)
    (hlo : ∀ v : ι → ℂ, γ * (∑ j, ‖v j‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, quadratic H v ≤ M * (∑ j, ‖v j‖ ^ 2)) :
    (cfc Real.log H) i i = (Real.log M : ℂ) - diagonalSeries (step H M) i := by
  let q := 1 - γ / M
  have hm : 0 < M := hγ.trans hM
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one₀ hm).mpr hM.le)
  have hq1 : q < 1 := sub_lt_self _ (div_pos hγ hm)
  have hql : ‖step H M‖ ≤ q := step_norm_le H hH.isHermitian hγ hM hlo hhi
  have hseries := (summable_diagonalSeries hq hq1 hql i).hasSum.tendsto_sum_nat
  have hpoly (n : ℕ) : (logPolynomial H M n) i i =
      (Real.log M : ℂ) - ∑ k ∈ range n, ((step H M) ^ (k + 1)) i i / (k + 1 : ℂ) := by
    simp only [logPolynomial, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, mul_one, Matrix.sum_apply]
    congr 1
    apply sum_congr rfl
    intro k _
    push_cast
    rw [div_eq_inv_mul]
  have hconv : Tendsto (fun n : ℕ => (logPolynomial H M n) i i) atTop
      (𝓝 ((Real.log M : ℂ) - diagonalSeries (step H M) i)) := by
    simp_rw [hpoly]
    exact tendsto_const_nhds.sub hseries
  have hlog : Tendsto (fun n : ℕ => (logPolynomial H M n) i i) atTop
      (𝓝 ((cfc Real.log H) i i)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hlim : Tendsto (fun n : ℕ => q ^ (n + 1) / (1 - q)) atTop (𝓝 0) := by
      simpa only [pow_succ, zero_mul, zero_div] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const q).div_const (1 - q)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    rw [norm_sub_rev]
    exact (entry_norm_le (cfc Real.log H - logPolynomial H M n) i i).trans
      (log_remainder_norm H hH hγ hM hlo hhi n)
  exact tendsto_nhds_unique hlog hconv

open FiniteRangeLogDet GaussianQuadraticElimination in
/-- The marked winding estimate for positive Hermitian matrix logarithms. -/
theorem norm_log_diagonal_sub_le (H K : Matrix ι ι ℂ) (hH : H.PosDef) (hK : K.PosDef)
    (i : ι) {γ M A d : ℝ} (hγ : 0 < γ) (hM : γ < M) (hA : 1 ≤ A)
    (hlo : ∀ v : ι → ℂ, γ * (∑ j, ‖v j‖ ^ 2) ≤ quadratic H v)
    (hhi : ∀ v : ι → ℂ, quadratic H v ≤ M * (∑ j, ‖v j‖ ^ 2))
    (hklo : ∀ v : ι → ℂ, γ * (∑ j, ‖v j‖ ^ 2) ≤ quadratic K v)
    (hkhi : ∀ v : ι → ℂ, quadratic K v ≤ M * (∑ j, ‖v j‖ ^ 2))
    (hwind : ∀ k : ℕ,
      ‖(step H M ^ k) i i - (step K M ^ k) i i‖ ≤ 2 * A ^ k * Real.exp (-d)) :
    ‖(cfc Real.log H) i i - (cfc Real.log K) i i‖ ≤
      (2 * Real.exp (-(decayFraction (1 - γ / M) A * d))) /
        (1 - Real.exp (Real.log (1 - γ / M) / 2)) := by
  have hm : 0 < M := hγ.trans hM
  have hq : 0 < 1 - γ / M := sub_pos.mpr ((div_lt_one₀ hm).mpr hM)
  have hq1 : 1 - γ / M < 1 := sub_lt_self _ (div_pos hγ hm)
  rw [log_diagonal_eq H hH i hγ hM hlo hhi, log_diagonal_eq K hK i hγ hM hklo hkhi]
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact diagonalSeries_sub_le _ _ i hq hq1 hA (step_norm_le H hH.isHermitian hγ hM hlo hhi)
    (step_norm_le K hK.isHermitian hγ hM hklo hkhi) hwind

end Series

end Mettapedia.ProbabilityTheory.MatrixLogWinding
