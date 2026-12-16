import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sharp sensitivity bounds for finite reweighting, including zeros outside the common support. -/
namespace Mettapedia.ProbabilityTheory.WitnessWeights
open Finset
variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def lower (R p : K) := p / (p + R * (1 - p))
def upper (R p : K) := R * p / (1 - p + R * p)

theorem bounds_of_cross {a b c d R : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < a+b) (hu : 0 < c+d) (hr : 1 ≤ R)
    (had : a*d ≤ R*b*c) (hbc : b*c ≤ R*a*d) :
    lower R (a/(a+b)) ≤ c/(c+d) ∧ c/(c+d) ≤ upper R (a/(a+b)) := by
  have ht₁ : 0 < a + R*b := by nlinarith
  have ht₂ : 0 < b + R*a := by nlinarith
  have h : 1 - a/(a+b) = b/(a+b) := by field_simp; ring
  unfold lower upper
  rw [h, ← mul_div_assoc, ← add_div, ← mul_div_assoc, ← add_div,
    div_div_div_cancel_right₀ ht.ne', div_div_div_cancel_right₀ ht.ne',
    div_le_div_iff₀ ht₁ hu,div_le_div_iff₀ hu ht₂]
  constructor <;> nlinarith

variable [Fintype ι]

theorem sum_tilt_le (u v f : ι → K) (R : K)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i j, u i ≠ 0 → v j ≠ 0 → f i ≤ R*f j) :
    (∑ i, u i * f i) * (∑ i, v i) ≤ R * (∑ i, u i) * (∑ i, v i * f i) := by
  rw [mul_sum _ _ R, Fintype.sum_mul_sum, Fintype.sum_mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hi : u i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h := mul_le_mul_of_nonneg_left (hr i j hi hj) (mul_nonneg (hu i) (hv j))
  convert h using 1 <;> ring

/-- The two vectors can be the masses of the true and false outcomes at each index.
The ratio hypothesis is required only across opposite outcomes of positive weight. -/
theorem reweight_bounds (u v f : ι → K) (R : K)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : 0 < (∑ i, u i) + ∑ i, v i)
    (ht' : 0 < (∑ i, u i * f i) + ∑ i, v i * f i)
    (hr : 1 ≤ R)
    (hf : ∀ i j, u i ≠ 0 → v j ≠ 0 → f i ≤ R*f j ∧ f j ≤ R*f i) :
    let p := (∑ i, u i) / ((∑ i, u i) + ∑ i, v i)
    let p' := (∑ i, u i * f i) / ((∑ i, u i * f i) + ∑ i, v i * f i)
    lower R p ≤ p' ∧ p' ≤ upper R p := by
  apply bounds_of_cross (sum_nonneg fun i _ => hu i) (sum_nonneg fun i _ => hv i) ht ht' hr
  · rw [mul_comm]
    exact sum_tilt_le v u f R hv hu fun j i hj hi => (hf i j hi hj).2
  · rw [mul_comm]
    exact sum_tilt_le u v f R hu hv fun i j hi hj => (hf i j hi hj).1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Two worlds of masses p and 1-p attain both endpoints. -/
theorem sharp (R p : K) :
    p * 1 / (p * 1 + (1-p)*R) = lower R p ∧
    p * R / (p * R + (1-p)*1) = upper R p := by
  simp [lower,upper,mul_comm,add_comm]

end Mettapedia.ProbabilityTheory.WitnessWeights
