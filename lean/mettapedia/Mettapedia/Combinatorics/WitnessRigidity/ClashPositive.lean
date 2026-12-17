import Mettapedia.Combinatorics.WitnessRigidity.ClashRectangle

/-!
# Summing positive semidefinite two-by-two forms over the integers
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {B : Type*} [Fintype B]

theorem twice_cross {a b c d e f : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (u : c^2 ≤ a*b) (v : f^2 ≤ d*e) :
    2*c*f ≤ a*e+d*b := by
  apply le_of_sq_le_sq _ (by positivity)
  have w := mul_le_mul u v (sq_nonneg f) (mul_nonneg ha hb)
  calc
    _ = 4 * (c^2 * f^2) := by ring
    _ ≤ 4 * (a*b * (d*e)) := mul_le_mul_of_nonneg_left w (by decide)
    _ ≤ _ := by nlinarith [sq_nonneg (a*e-d*b)]

theorem aggregate_square (a b c : B → ℤ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, (c i)^2 ≤ a i * b i) : (∑ i, c i)^2 ≤ (∑ i, a i) * ∑ i, b i := by
  classical
  suffices q : ∀ U : Finset B, (∑ i ∈ U, c i)^2 ≤ (∑ i ∈ U, a i) * ∑ i ∈ U, b i from q _
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | insert j U n ih =>
    rw [sum_insert n,sum_insert n,sum_insert n]
    have w := twice_cross (ha j) (hb j) (sum_nonneg fun i (_ : i ∈ U) => ha i)
      (sum_nonneg fun i (_ : i ∈ U) => hb i) (h j) ih
    nlinarith [h j]

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
