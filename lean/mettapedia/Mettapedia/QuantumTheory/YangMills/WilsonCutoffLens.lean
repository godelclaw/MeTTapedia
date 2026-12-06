/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Width and cutoff coordinates of a two-face Haar lens

The two face holonomies sharing a single variable give two spherical
caps. The width of their intersection factors at tangency. In slice
coordinates the two cap excesses and the squared transverse radius
are explicit, including the vanishing factors at the boundaries.
-/

set_option autoImplicit false
namespace Mettapedia.QuantumTheory.YangMills.WilsonCutoffLens

open Real

/-- Rationalize the width of a disk slice of the two-cap intersection. -/
theorem cap_width_mul (r t u : ℝ) (hu : 0 ≤ 1 - u ^ 2) :
    (cos t * sqrt (1 - u ^ 2) - (cos r + sin t * u)) *
        (cos t * sqrt (1 - u ^ 2) + (cos r + sin t * u)) =
      (sin (r - t) - u) * (sin (r + t) + u) := by
  rw [sin_sub, sin_add]
  linear_combination (cos t)^2 * sq_sqrt hu - (cos t)^2 * sin_sq_add_cos_sq r -
    (u^2 - (cos r)^2) * sin_sq_add_cos_sq t

/-- At a point of the slice between the lower chord bound and the unit
disk, both constraints have the same term proportional to the width. -/
theorem slice_excesses (x u c s b ρ Δ : ℝ) (hx : c * x = b + s * |u| + c * ρ * Δ) :
    (c * x + s * u - b = c * ρ * Δ + s * (|u| + u)) ∧
    (c * x - s * u - b = c * ρ * Δ + s * (|u| - u)) := by
  rw [hx]
  constructor <;> ring

/-- The second pair of quaternion coordinates occupies a circle whose
squared radius vanishes linearly at the top of the slice. -/
theorem transverse_radius_sq (x u a ρ Δ : ℝ)
    (ha : a ^ 2 = 1 - u ^ 2) (hx : a - x = (1 - ρ) * Δ) :
    1 - x ^ 2 - u ^ 2 = (1 - ρ) * Δ * (a + x) := by
  rw [← hx]
  nlinarith only [ha]

/-- In the hemisphere chart the real-coordinate deficit has order two
in the transverse scale, even when the axial scale has order two. -/
theorem scaled_real_deficit (x u y z ε : ℝ) (hx : 0 ≤ x)
    (hunit : x ^ 2 + (ε ^ 2 * u) ^ 2 + (ε * y) ^ 2 + (ε * z) ^ 2 = 1) :
    1 - x = ε ^ 2 * ((ε ^ 2 * u ^ 2 + y ^ 2 + z ^ 2) / (1 + x)) := by
  field_simp [show 1 + x ≠ 0 by linarith]
  linear_combination -hunit

/-- A cutoff in a transverse direction contains a first-order term
in the square-root scale of the shrinking two-face region. -/
theorem transverse_cap_excess (x u y z ε c s : ℝ) (hx : 0 ≤ x)
    (hunit : x ^ 2 + (ε ^ 2 * u) ^ 2 + (ε * y) ^ 2 + (ε * z) ^ 2 = 1) :
    c * x + s * (ε * y) - c =
      ε * (s * y - ε * c * ((ε ^ 2 * u ^ 2 + y ^ 2 + z ^ 2) / (1 + x))) := by
  have h := scaled_real_deficit x u y z ε hx hunit
  linear_combination -c * h

/-- The limiting three-cut density has a positive cell on the favored
side of the transverse cutoff. Here `a` is the scaled axial sine and
`b` is the cosine of the cutoff radius. -/
theorem three_cap_limit_density_lower {a b u y z : ℝ} (ha : 5 / 6 ≤ a) (hb : b ≤ 1)
    (hu : |u| ≤ 1 / 4) (hy₁ : 1 / 8 ≤ y) (hy₂ : y ≤ 1 / 4) (hz : |z| ≤ 1 / 4) :
    (1 / 2 : ℝ) ^ 10 * (1 / 8 : ℝ) ^ 5 ≤
      (max 0 (a * (1 + u) - (b / 2) * (y ^ 2 + z ^ 2))) ^ 5 *
      (max 0 (a * (1 - u) - (b / 2) * (y ^ 2 + z ^ 2))) ^ 5 * (max 0 y) ^ 5 := by
  have hradius : y ^ 2 + z ^ 2 ≤ 1 / 8 := by
    obtain ⟨hl, hh⟩ := abs_le.mp hz
    nlinarith only [mul_nonneg (by linarith : 0 ≤ (1 : ℝ) / 4 - y)
        (by linarith : 0 ≤ (1 : ℝ) / 4 + y),
      mul_nonneg (by linarith : 0 ≤ (1 : ℝ) / 4 - z)
        (by linarith : 0 ≤ (1 : ℝ) / 4 + z)]
  have hpenalty : (b / 2) * (y ^ 2 + z ^ 2) ≤ 1 / 16 := calc
    _ ≤ (1 / 2) * (y ^ 2 + z ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by linarith
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  have hl : 1 / 2 ≤ a * (1 + u) - (b / 2) * (y ^ 2 + z ^ 2) := by
    have h := mul_le_mul ha (show 3 / 4 ≤ 1 + u by linarith) (by norm_num) (by linarith : 0 ≤ a)
    linarith
  have hh : 1 / 2 ≤ a * (1 - u) - (b / 2) * (y ^ 2 + z ^ 2) := by
    have h := mul_le_mul ha (show 3 / 4 ≤ 1 - u by linarith) (by norm_num) (by linarith : 0 ≤ a)
    linarith
  rw [show (1 / 2 : ℝ) ^ 10 = (1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 5 by norm_num]
  gcongr
  · exact hl.trans (le_max_right _ _)
  · exact hh.trans (le_max_right _ _)
  · exact hy₁.trans (le_max_right _ _)

end Mettapedia.QuantumTheory.YangMills.WilsonCutoffLens
