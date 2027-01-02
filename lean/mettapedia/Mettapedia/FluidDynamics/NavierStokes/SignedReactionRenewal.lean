module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum of a corrected stretching rate on the cosine cube

The motivating periodic velocity is
`a (-sin x cos z - 2 sin y, 2 sin x, cos x sin z)`. The arguments of
`correctedRate` represent the three coordinate cosines. For `ν > 0`
and `κ ≥ 0`, the choice `a = (2κ + 4)ν` gives a maximum of `a` at
`(1,1,1)` and satisfies `a (a - 3ν) > 0`. These are scalar inequalities
at the initial time. They give no comparison at positive times.
-/

@[expose] public section

noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.SignedReactionRenewal

/-- Regularized squared vorticity factor on the cosine cube. -/
def denominator (x y z : ℝ) : ℝ :=
  (1 - x ^ 2) * (1 - z ^ 2) + (x + y) ^ 2 + 4

/-- Polynomial multiplying the gradient correction. -/
def gradientShape (x y z : ℝ) : ℝ :=
  2 + z ^ 2 - y ^ 2 - 2 * x ^ 2 * z ^ 2

/-- Difference between the denominator and the uncorrected numerator at unit amplitude. -/
def maximumGap (x y z : ℝ) : ℝ :=
  denominator x y z - 2 * x * z * (x + y) ^ 2

/-- Rational stretching rate with a gradient correction of strength `κ`. -/
def correctedRate (ν κ a x y z : ℝ) : ℝ :=
  (2 * a * x * z * (x + y) ^ 2 + 2 * κ * ν * gradientShape x y z) /
    denominator x y z

theorem denominator_pos (x y z : ℝ) (hx : x ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1) :
    0 < denominator x y z := by
  have hp := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)
  unfold denominator
  nlinarith [sq_nonneg (x + y)]

theorem gradientShape_nonneg (x y z : ℝ)
    (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1) :
    0 ≤ gradientShape x y z := by
  have h₁ := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hz)
  have h₂ := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg z)
  unfold gradientShape
  nlinarith

/-- Two polynomial certificates cover the entire cube, including its
boundary and all points attaining the maximum. -/
theorem gradientShape_le_maximumGap (x y z : ℝ)
    (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1) :
    gradientShape x y z ≤ maximumGap x y z := by
  have hxz : 0 ≤ 1 - x * z := by nlinarith [sq_nonneg (x - z)]
  have ht := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)
  by_cases hw : (x + y) ^ 2 ≤ 1
  · have h₁ := mul_nonneg hxz (sq_nonneg (x + y))
    have h₂ := mul_nonneg (sq_nonneg x) (sq_nonneg z)
    have hid : maximumGap x y z - gradientShape x y z =
        (1 - x ^ 2) * (1 - z ^ 2) + (1 - (x + y) ^ 2) +
        (1 - z ^ 2) + y ^ 2 + 2 * x ^ 2 * z ^ 2 +
        2 * (1 - x * z) * (x + y) ^ 2 := by
      unfold maximumGap denominator gradientShape
      ring
    nlinarith [sq_nonneg y]
  · have h₁ := mul_nonneg hxz (sub_nonneg.mpr (le_of_not_ge hw))
    have hid : maximumGap x y z - gradientShape x y z =
        3 * ((1 - x ^ 2) * (1 - z ^ 2)) + (x - y) ^ 2 +
        (x - z) ^ 2 + (2 - x ^ 2 - y ^ 2) +
        2 * (1 - x * z) * ((x + y) ^ 2 - 1) := by
      unfold maximumGap denominator gradientShape
      ring
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z)]

theorem correctedRate_le_amplitude (ν κ a x y z : ℝ)
    (ha : 0 ≤ a) (hκ : 2 * κ * ν ≤ a)
    (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1) :
    correctedRate ν κ a x y z ≤ a := by
  have hj := gradientShape_nonneg x y z hx hy hz
  have hg := gradientShape_le_maximumGap x y z hx hy hz
  have h₁ := mul_nonneg (sub_nonneg.mpr hκ) hj
  have h₂ := mul_nonneg ha (sub_nonneg.mpr hg)
  unfold correctedRate
  apply (div_le_iff₀ (denominator_pos x y z hx hz)).mpr
  unfold maximumGap at h₂
  nlinarith

theorem correctedRate_at_origin (ν κ a : ℝ) :
    correctedRate ν κ a 1 1 1 = a := by
  unfold correctedRate denominator gradientShape
  ring

/-- The maximum is attained at the corner for an amplitude strictly above `3ν`. -/
theorem parameters_with_positive_initial_rate (ν κ : ℝ) (hν : 0 < ν) (hκ : 0 ≤ κ) :
    ∃ a : ℝ, 0 < a ∧ 2 * κ * ν ≤ a ∧ 0 < a * (a - 3 * ν) ∧
      correctedRate ν κ a 1 1 1 = a ∧
      ∀ x y z : ℝ, x ^ 2 ≤ 1 → y ^ 2 ≤ 1 → z ^ 2 ≤ 1 →
        correctedRate ν κ a x y z ≤ a := by
  let a := (2 * κ + 4) * ν
  have hκν := mul_nonneg hκ hν.le
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hbound : 2 * κ * ν ≤ a := by dsimp [a]; nlinarith
  have hgap : 0 < a - 3 * ν := by dsimp [a]; nlinarith
  exact ⟨a, ha, hbound, mul_pos ha hgap, correctedRate_at_origin ν κ a,
    fun x y z hx hy hz ↦ correctedRate_le_amplitude ν κ a x y z ha.le hbound hx hy hz⟩

end Mettapedia.FluidDynamics.NavierStokes.SignedReactionRenewal
