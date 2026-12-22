import Mettapedia.Combinatorics.WitnessRigidity.TensorTrial

/-!
# One earlier mixture and a family of conditional mixtures
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

theorem Trial.factor (t : Trial (n+k)) :
    ∃ (q : Trial n) (r : Point n → Trial k),
      t.cost ≤ q.cost ∧ ∀ x, q.load x ≤ (r x).cost ∧
        ∀ v, (r x).load v ≤ t.load (join x v) := by
  choose p s z a h using fun i => retain (n := n) (k := k) (t.test i)
  choose u b l d using fun i x => h i x
  let q : Trial n := ⟨t.I,p,fun i => t.w i * rate (s i),z,
    fun i => mul_pos (t.pos i) (rate_pos _),t.some⟩
  let r : Point n → Trial k := fun x => ⟨t.I,fun i => u i x,
    fun i => t.w i * score (p i) x, fun i => b i x,
    fun i => mul_pos (t.pos i) (score_pos _ _),t.some⟩
  refine ⟨q,r,?_,fun x => ⟨?_,fun v => ?_⟩⟩
  · change t.cost ≤ ∑ i, t.w i * rate (s i) * rate (p i).totalDegree
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc,mul_comm (rate _),← rate_add]
    exact mul_le_mul_of_nonneg_left (rate_anti (a i)) (t.pos _).le
  · change (∑ i, t.w i * rate (s i) * score (p i) x) ≤
      ∑ i, t.w i * score (p i) x * rate (u i x).totalDegree
    refine sum_le_sum fun i _ => ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (rate_anti (l i x))
      (mul_pos (t.pos _) (score_pos _ _)).le
  · change (∑ i, t.w i * score (p i) x * score (u i x) v) ≤ t.load (join x v)
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc,score,score,← pay_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (d i x v)) (t.pos _).le

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
