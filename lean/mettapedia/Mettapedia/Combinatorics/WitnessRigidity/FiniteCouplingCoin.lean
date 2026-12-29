import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingOptimum

/-!
# Counts in a set of independent coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
variable {P : X → Prop} {S T : Finset I} {i : I} {p q : ℝ}

def count (P : X → Prop) (S : Finset I) (x : I → X) := (S.filter (fun i => P (x i))).card

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem count_zero {x : I → X} : count P S x = 0 ↔ ∀ i ∈ S, ¬ P (x i) := by
  simp [count,filter_eq_empty_iff]

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem count_real (P : X → Prop) (S : Finset I) (x : I → X) :
    (count P S x : ℝ) = ∑ i ∈ S, hit (P (x i)) := by
  simp only [count,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem count_step (hi : i ∉ S) (x : I → X) (v : X) :
    count P (insert i S) (Function.update x i v) =
      (if P v then 1 else 0) + count P S x := by
  have he : S.filter (fun j => P (Function.update x i v j)) =
      S.filter (fun j => P (x j)) := by
    refine filter_congr (fun j hj => ?_)
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  rw [count,filter_insert,he,Function.update_self]
  by_cases h : P v
  · rw [ite_eq_left h,ite_eq_left h,card_insert_of_notMem
      (fun hh => hi (mem_filter.mp hh).1),add_comm]
    rfl
  simp [h,count]

omit [Fintype I] in
theorem complement (P : X → Prop) : prob (fun u => ¬ P u) = 1 - prob P := by
  have he (x : X) : hit (¬ P x) = 1-hit (P x) := by
    by_cases h : P x <;> simp [h]
  simp_rw [prob,he]
  rw [expect_sub_distrib,Fintype.expect_const]

theorem mean_count (P : X → Prop) (S : Finset I) :
    (𝔼 x, (count P S x : ℝ)) = S.card * prob P := by
  simp_rw [count_real]
  rw [expect_sum_comm]
  have he (i : I) : (𝔼 x : I → X, hit (P (x i))) = prob P := by
    rw [← ReadProduct.refresh (fun x : I → X => hit (P (x i))) i]
    simp_rw [Function.update_self]
    exact Fintype.expect_const _
  simp_rw [he,sum_const,nsmul_eq_mul]

theorem zero_count (P : X → Prop) (S : Finset I) :
    prob (fun x => count P S x = 0) = (1-prob P)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [count,prob]
  | @insert i S hi ih =>
    have he (x : I → X) (u : X) :
        hit (count P (insert i S) (Function.update x i u) = 0) =
          hit (¬ P u) * hit (count P S x = 0) := by
      rw [count_step hi]
      by_cases h : P u <;> simp [h]
    unfold prob at ih ⊢
    rw [← ReadProduct.refresh (fun x => hit (count P (insert i S) x = 0)) i]
    simp_rw [he,← expect_mul]
    rw [← mul_expect,ih,card_insert_of_notMem hi,pow_succ']
    exact congrArg (· * _) (complement P)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
