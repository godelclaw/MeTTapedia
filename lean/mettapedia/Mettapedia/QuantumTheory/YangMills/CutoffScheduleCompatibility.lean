import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry

/-!
# Odd ultraviolet refinements and dyadic histories

At fixed physical period `p`, a cutoff side of the form `p * q`, with `q` odd,
has exactly the same divisibility by powers of two as `p`. It consequently
cannot support dyadic histories of unbounded depth. The obstruction concerns
identification of cutoff families, rather than the existence of either family.

The odd-refinement convention occurs in `YM/Lattice/Scale.lean` of
[the October Wilson construction](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission).
The statements below require only the explicit oddness hypothesis; they do
not import that construction or identify its measure with a generated law.
-/

namespace Mettapedia.QuantumTheory.YangMills.CutoffScheduleCompatibility

open Filter

/-- Odd refinement preserves every power-of-two divisibility test. -/
theorem dyadic_dvd_odd_refinement (p q j : ℕ) (hq : Odd q) :
    2 ^ j ∣ p * q ↔ 2 ^ j ∣ p :=
  (hq.coprime_two_left.pow_left j).dvd_mul_right

/-- A simple, deliberately loose depth bound uniform in the odd refinement. -/
theorem depth_lt_period {p q j : ℕ} (hp : 0 < p) (hq : Odd q)
    (h : 2 ^ j ∣ p * q) : j < p := by
  have hle := Nat.le_of_dvd hp ((dyadic_dvd_odd_refinement p q j hq).mp h)
  exact lt_of_lt_of_le (Nat.lt_two_pow_self : j < 2 ^ j) hle

/-- On a fixed-period odd-refinement family, divergent depths eventually fail
the divisibility needed for an exact dyadic torus history. -/
theorem eventually_not_dyadic_dvd {ι : Type*} {l : Filter ι}
    {p : ℕ} (hp : 0 < p) (q j : ι → ℕ)
    (hq : ∀ i, Odd (q i)) (hj : Tendsto j l atTop) :
    ∀ᶠ i in l, ¬ 2 ^ j i ∣ p * q i := by
  filter_upwards [hj.eventually_ge_atTop p] with i hi hdiv
  exact (not_lt_of_ge hi) (depth_lt_period hp (hq i) hdiv)

/-- The existing exact dyadic lattice geometry meets the obstruction already
at the level of its side length, before any measure or observable is compared. -/
theorem scaleIndex_ne_odd_refinement {p : ℕ} (hp : 0 < p)
    (q n j : ℕ) (hq : Odd q) (hj : p ≤ j) :
    WilsonDyadicGeometry.scaleIndex n j + 3 ≠ p * q := by
  intro heq
  have hdiv : 2 ^ j ∣ p * q := by
    rw [← heq, WilsonDyadicGeometry.scaleIndex_side]
    exact dvd_mul_right _ _
  exact (not_lt_of_ge hj) (depth_lt_period hp hq hdiv)

/-- A fixed side-four physical period permits no third dyadic elimination,
regardless of the number of odd factor-three ultraviolet refinements. -/
theorem four_times_three_pow_not_eight_dvd (n : ℕ) :
    ¬ 8 ∣ 4 * 3 ^ n := by
  have hodd : Odd (3 ^ n) := (by decide : Odd (3 : ℕ)).pow
  rw [show 8 = 2 ^ 3 by norm_num,
    dyadic_dvd_odd_refinement 4 (3 ^ n) 3 hodd]
  norm_num

end Mettapedia.QuantumTheory.YangMills.CutoffScheduleCompatibility
