import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadRatio

/-!
# Controlling the size of the short residuals by the binomial theorem
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


theorem binomial (hx : 1 ≤ x) (m l : ℕ) :
    (volume m l : ℝ) ≤ x^l * Real.exp (m/x) := by
  let f := fun j => (1/x)^j * (m.choose j : ℝ)
  have hp : 0 < x := by linarith
  calc
    _ ≤ x^l * ∑ j ∈ range l, f j := by
      unfold volume
      rw [Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro j hj
      have hh := pow_le_pow_right₀ hx (mem_range.mp hj).le
      calc
        _ = x^j * f j := by unfold f; rw [div_pow,one_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (by unfold f; positivity)
    _ ≤ x^l * ∑ j ∈ range (m+1), f j := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total l (m+1) with h|h
      · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => by unfold f; positivity
      exact (sum_subset (range_mono h) fun j _ hj => by
        have := Nat.choose_eq_zero_of_lt (by simp at hj; omega : m < j)
        simp [f,this]).ge
    _ = x^l * (1/x+1)^m := by rw [add_pow]; simp [f]
    _ ≤ _ := by
      rw [show (m:ℝ)/x = m*(1/x) by ring,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) (by positivity)

theorem volume_exponential (hx : 1 ≤ x) (m l : ℕ) :
    (volume m l : ℝ) ≤ Real.exp (l * Real.log x + m/x) := by
  have hp : 0 < x := by linarith
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
  exact binomial hx m l

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
