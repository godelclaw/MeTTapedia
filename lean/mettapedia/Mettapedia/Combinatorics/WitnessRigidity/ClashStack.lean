import Mettapedia.Combinatorics.WitnessRigidity.ClashGauss

/-!
# Bounding the squared size of a sum by its active slices
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy
variable {B X : Type*} [Fintype B] [Fintype X]

theorem squared_sum (u : B → ℤ) (S : Finset B) (h : ∀ b, b ∉ S → u b = 0) :
    (∑ b, u b)^2 ≤ (S.card : ℤ) * ∑ b, u b ^ 2 := by
  have t := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) u
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at t
  rw [← sum_subset (subset_univ S) (f := u) fun b _ n => h b n]
  exact t.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (by positivity))

theorem stack (u : B → X → F) (S : Finset B)
    (h : ∀ b, b ∉ S → corr (u b) (u b) = 0) :
    corr (Function.uncurry u) (Function.uncurry u) ≤
      S.card * ∑ b, corr (u b) (u b) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 3)
  rw [gram,mul_left_comm,mul_sum, mul_sum]
  simp only [Fintype.sum_prod_type,Function.uncurry,gram,← sq]
  conv_rhs => rw [← mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  apply squared_sum
  intro b n
  have t := gram (u b) (u b)
  rw [h b n,mul_zero] at t
  simp only [← sq] at t
  have z := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) =>
    sq_nonneg (∑ x, tr (j+u b x)))).mp t.symm a (mem_univ _)
  exact sq_eq_zero_iff.mp z

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
