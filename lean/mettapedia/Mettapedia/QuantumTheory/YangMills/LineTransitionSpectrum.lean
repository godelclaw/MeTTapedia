import Mettapedia.Analysis.OrthonormalOperatorBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Multiplicity estimates for the ordered Haar transition

If the observed group coefficient has the same correlations with many
orthogonal copies of an input matrix block, Bessel's inequality limits
the operator norm on that block. The copies are orthogonal in the
unconditional space. They may become identical after conditioning.

The last estimates use the dimensions for the four families of lines.
The construction of the coefficient basis and its identification with
the actual Haar transition are separate representation theoretic steps.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.LineTransitionSpectrum

open Finset
open scoped InnerProductSpace

section Multiplicity

variable {𝕜 H E K I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype K] [Fintype I]

/-- Test a whole matrix of coefficients in each copy against one
output vector. The estimate retains the multiplicity factor. -/
theorem repeated (x : H) (v : K × I × I → H) (hv : Orthonormal 𝕜 v)
    (b : OrthonormalBasis I 𝕜 E) (T : E →L[𝕜] E)
    {D L : ℝ} (hl : 0 ≤ L)
    (h : ∀ k i j, L * ‖⟪v (k,i,j), x⟫_𝕜‖^2 =
      D^2 * ‖⟪b j, T (b i)⟫_𝕜‖^2) :
    Fintype.card K * D^2 * ‖T‖^2 ≤ L * ‖x‖^2 := by
  have he := mul_le_mul_of_nonneg_left (hv.sum_inner_products_le (s := univ) x) hl
  rw [mul_sum,Fintype.sum_prod_type] at he
  simp only [Fintype.sum_prod_type,h,← mul_sum,b.sum_sq_norm_inner_right,
    sum_const,card_univ,nsmul_eq_mul] at he
  rw [← mul_assoc,mul_comm (D^2)] at he
  exact (mul_le_mul_of_nonneg_left (T.norm_sq_le_sum_orthonormalBasis b)
    (by positivity : 0 ≤ (Fintype.card K : ℝ) * D^2)).trans he

end Multiplicity


/-- The active dimensions start at two. Their product pays for
the dimension of the largest simultaneous irreducible. -/
lemma dimension {I : Type*} (d : I → ℝ) (hd : ∀ i, 2 ≤ d i) (s : Finset I) :
    4^s.card * (1 + ∑ i ∈ s, (d i - 2)) ≤ (∏ i ∈ s, d i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,pow_succ,mul_pow]
    have hs : 0 ≤ ∑ j ∈ s, (d j - 2) := sum_nonneg fun j _ => sub_nonneg.mpr (hd j)
    have h : 4 * (1 + (d i - 2 + ∑ j ∈ s, (d j - 2))) ≤
        d i ^ 2 * (1 + ∑ j ∈ s, (d j - 2)) := by
      have hh : 0 ≤ d i ^ 2 - 4 := by nlinarith [hd i]
      nlinarith only [sq_nonneg (d i - 2),mul_nonneg hh hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sq_nonneg (d i)))
    rw [mul_assoc, mul_left_comm (d i ^ 2)]
    exact mul_le_mul_of_nonneg_left h (by positivity)

lemma support_count {r h : ℕ} (hr : r = 4 ∨ r = 6 ∨ r = 7)
    (hp : 1 ≤ h) (hle : h ≤ r) :
    256 * (1+2*h) ≤ 9 * 4^h * (2*r).choose (2*h) := by
  rcases hr with rfl | rfl | rfl <;> interval_cases h <;> decide

theorem dimension_cost {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}
    (hr : r = 4 ∨ r = 6 ∨ r = 7) (hle : Fintype.card I ≤ r)
    (d : I → ℝ) (hd : ∀ i, 2 ≤ d i) :
    1 + 2 * (∑ i, (d i - 1)) ≤
      ((2*r).choose (2*Fintype.card I) : ℝ) * (∏ i, d i)^2 * (3/16:ℝ)^2 := by
  have hp := Fintype.card_pos (α := I)
  have hc : (256:ℝ) * (1 + 2 * Fintype.card I) ≤
      9 * 4^(Fintype.card I) * (2*r).choose (2*Fintype.card I) := by
    exact_mod_cast support_count hr hp hle
  have hs : 0 ≤ ∑ i, (d i - 2) := sum_nonneg fun j _ => sub_nonneg.mpr (hd j)
  have hs' : ∑ i, (d i - 1) = ∑ i, (d i - 2) + (Fintype.card I : ℝ) := by
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  have hp' : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast hp
  have he := dimension d hd univ
  rw [card_univ] at he
  rw [hs']
  linarith only [mul_le_mul_of_nonneg_right hc (add_nonneg zero_le_one hs),
    mul_le_mul_of_nonneg_left he
      (show 0 ≤ ((2*r).choose (2*Fintype.card I) : ℝ) by positivity),
    mul_le_mul_of_nonneg_right hp' hs, hs]

/-- Uniform loss for a nontrivial block. Here the index type I
lists the active offsets and K labels the orthogonal copies. -/
theorem coefficient {𝕜 H E K I J : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype K] [Fintype J]
    [Fintype I] [Nonempty I] {r : ℕ}
    (hr : r = 4 ∨ r = 6 ∨ r = 7) (hle : Fintype.card I ≤ r)
    (d : I → ℝ) (hd : ∀ i, 2 ≤ d i)
    (hk : (2*r).choose (2*Fintype.card I) ≤ Fintype.card K)
    (x : H) (hx : ‖x‖ = 1) (v : K × J × J → H) (hv : Orthonormal 𝕜 v)
    (b : OrthonormalBasis J 𝕜 E) (T : E →L[𝕜] E)
    {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ 1 + 2 * ∑ i, (d i - 1))
    (h : ∀ k i j, L * ‖⟪v (k,i,j), x⟫_𝕜‖^2 =
      (∏ i, d i)^2 * ‖⟪b j, T (b i)⟫_𝕜‖^2) :
    ‖T‖ ≤ 3 / 16 := by
  have he := repeated x v hv b T hl h
  rw [hx,one_pow,mul_one] at he
  have hp := Nat.choose_pos (show 2 * Fintype.card I ≤ 2*r from Nat.mul_le_mul_left 2 hle)
  have hc : (0:ℝ) < Fintype.card K := by exact_mod_cast hp.trans_le hk
  have hd' : 0 < ∏ i, d i := prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hd i)
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ (mul_pos hc (sq_pos_of_pos hd'))
  refine he.trans (hu.trans ((dimension_cost hr hle d hd).trans ?_))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)) (by positivity)

end Mettapedia.QuantumTheory.YangMills.LineTransitionSpectrum
