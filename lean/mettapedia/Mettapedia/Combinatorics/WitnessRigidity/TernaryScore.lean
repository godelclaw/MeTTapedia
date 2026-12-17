import Mettapedia.Combinatorics.WitnessRigidity.RowBasis

/-!
# A real-valued test for the zero frequency

The two integer contrasts give the real and imaginary parts of a
ternary character up to factors. The exact identity for a difference
lets us bound bias using integers throughout.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι : Type*} [DecidableEq ι] {X Y S T x y : Finset ι}
    {a : ι → ι → F} {i j : ι} {d : ι → F}

def score (t : F) : ℤ := if t = 0 then 2 else -1

def skew (t : F) : ℤ := if t = 1 then 1 else if t = 2 then -1 else 0

theorem difference (u v : F) :
    score u * score v + 3 * skew u * skew v = 2 * score (u-v) := by
  revert u v; decide

theorem step (u v : F) (nz : v ≠ 0) : score u + score (u+v) = -score (u-v) := by
  revert u v; decide

theorem linear_score (Y : Finset ι) (d : ι → F) (c : F) :
    |∑ y ∈ Y.powerset, score (c + ∑ j ∈ y, d j)| ≤
      2 * (2:ℤ)^(Y.filter fun j => d j = 0).card := by
  induction Y using Finset.induction_on generalizing c with
  | empty => simp only [powerset_empty,sum_singleton,sum_empty,add_zero,filter_empty,card_empty]
             revert c; decide
  | @insert j Y hj ih =>
    rw [sum_powerset_insert hj,filter_insert]
    have eq (y : Finset ι) (hy : y ∈ Y.powerset) :
        score (c + ∑ i ∈ insert j y, d i) = score ((c + d j) + ∑ i ∈ y, d i) := by
      rw [sum_insert (notMem_mono (mem_powerset.mp hy) hj),add_assoc]
    rw [sum_congr rfl eq]
    by_cases hz : d j = 0
    · rw [ite_eq_left hz,card_insert_of_notMem (fun h => hj (mem_filter.mp h).1),pow_succ,
        hz,add_zero,← two_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
      linarith [ih c]
    rw [ite_eq_right hz,← sum_add_distrib]
    have s (y : Finset ι) :
        score (c + ∑ i ∈ y, d i) + score (c + d j + ∑ i ∈ y, d i) =
        -score (c - d j + ∑ i ∈ y, d i) := by
      rw [add_right_comm c (d j),step _ _ hz,sub_add_eq_add_sub]
    simp_rw [s,sum_neg_distrib,abs_neg]
    exact ih _

theorem restricted_score (sub : T ⊆ Y) (d : ι → F) (c : F) :
    (2:ℤ)^T.card * (∑ y ∈ Y.powerset, score (c + ∑ j ∈ y, d j)) ≤
      2 * 2^Y.card * 2^(T.filter fun j => d j = 0).card := by
  have cmp := card_le_card (filter_subset_filter (fun j => ¬ d j = 0) sub)
  have := card_filter_add_card_filter_not (s := T) (fun j => d j = 0)
  have := card_filter_add_card_filter_not (s := Y) (fun j => d j = 0)
  have le : T.card + (Y.filter fun j => d j = 0).card ≤
      Y.card + (T.filter fun j => d j = 0).card := by omega
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (linear_score Y d c))
    (by positivity : 0 ≤ (2:ℤ)^T.card)).trans
  rw [mul_left_comm,← pow_add,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) le) (by decide)

theorem collision {α : Type*} (A : Finset α) (g : α → F) :
    (∑ x ∈ A, score (g x))^2 ≤
      2 * ∑ x ∈ A, ∑ y ∈ A, score (g x - g y) := by
  have eq :
      (∑ x ∈ A, score (g x))^2 + 3 * (∑ x ∈ A, skew (g x))^2 =
      2 * ∑ x ∈ A, ∑ y ∈ A, score (g x - g y) := by
    rw [sq,sq,sum_mul,sum_mul, mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [mul_sum,← mul_assoc,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun y _ => difference ..)
  rw [← eq]
  exact le_add_of_nonneg_right (by positivity)

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
