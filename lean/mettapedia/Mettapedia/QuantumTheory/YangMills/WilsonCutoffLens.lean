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

end Mettapedia.QuantumTheory.YangMills.WilsonCutoffLens
