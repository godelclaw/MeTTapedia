module

public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular and axial phase counts for two helical parents

A positive parent has phase label `(m, 1)` and its conjugate has label
`(-m, -1)`. These finite arithmetic results count the labels of products.
For adjacent even angular indices `2k` and `2(k+1)`, the least order
with angular index zero and nonzero axial index is exactly `2k+1`.

The application to amplitude derivatives of the Navier–Stokes evolution
requires a base preserving phase labels and quadratic interactions adding
them. The count alone leaves the interaction coefficient undetermined.
-/

@[expose] public section

namespace Mettapedia.FluidDynamics.NavierStokes.HelicalPhaseSelection

/-- Multiplicities of the two parents and their complex conjugates. -/
structure ParentCounts where
  firstPos : ℕ
  firstNeg : ℕ
  secondPos : ℕ
  secondNeg : ℕ

namespace ParentCounts

/-- Total number of factors. -/
def order (c : ParentCounts) : ℕ :=
  c.firstPos + c.firstNeg + c.secondPos + c.secondNeg

/-- Angular index of the product. -/
def angular (m n : ℤ) (c : ParentCounts) : ℤ :=
  m * ((c.firstPos : ℤ) - c.firstNeg) +
    n * ((c.secondPos : ℤ) - c.secondNeg)

/-- Axial index, with each positive parent having index one. -/
def axial (c : ParentCounts) : ℤ :=
  (c.firstPos : ℤ) - c.firstNeg + c.secondPos - c.secondNeg

/-- Adjacent even angular indices can delay the first angular mean with
nonzero axial index to arbitrarily high order. -/
theorem minimum_order_adjacent (k : ℕ) (c : ParentCounts)
    (hang : c.angular (2 * (k : ℤ)) (2 * ((k : ℤ) + 1)) = 0)
    (hax : c.axial ≠ 0) : 2 * k + 1 ≤ c.order := by
  let x : ℤ := (c.firstPos : ℤ) - c.firstNeg
  let y : ℤ := (c.secondPos : ℤ) - c.secondNeg
  have hk : (0 : ℤ) ≤ k := by positivity
  have hkp : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
  have hh : 2 * (k : ℤ) * x + 2 * ((k : ℤ) + 1) * y = 0 := hang
  have hx : x = ((k : ℤ) + 1) * (x + y) := by nlinarith [hh]
  have hy : y = -(k : ℤ) * (x + y) := by nlinarith [hh]
  have hn : x + y ≠ 0 := by
    intro h
    apply hax
    dsimp [x, y] at h
    simp only [axial]
    omega
  have hpos : (0 : ℤ) < |x + y| := abs_pos.mpr hn
  have hone : (1 : ℤ) ≤ |x + y| := by omega
  have hsum : |x| + |y| = (2 * (k : ℤ) + 1) * |x + y| := by
    calc
      |x| + |y| = |((k : ℤ) + 1) * (x + y)| + |-(k : ℤ) * (x + y)| :=
        congrArg₂ (fun p q : ℤ ↦ |p| + |q|) hx hy
      _ = (2 * (k : ℤ) + 1) * |x + y| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hk, abs_of_nonneg hkp]
        ring
  have hxb : |x| ≤ (c.firstPos : ℤ) + c.firstNeg := by
    rw [abs_le]
    dsimp [x]
    constructor <;> omega
  have hyb : |y| ≤ (c.secondPos : ℤ) + c.secondNeg := by
    rw [abs_le]
    dsimp [y]
    constructor <;> omega
  have horder : |x| + |y| ≤ (c.order : ℤ) := by
    simp only [order, Nat.cast_add]
    omega
  have hmul := mul_le_mul_of_nonneg_left hone (show (0 : ℤ) ≤ 2 * k + 1 by omega)
  have hmain : 2 * (k : ℤ) + 1 ≤ (c.order : ℤ) := by
    rw [hsum] at horder
    nlinarith [hmul]
  exact_mod_cast hmain

/-- Use `k + 1` copies of the first parent and `k` conjugates of the second. -/
def adjacentWitness (k : ℕ) : ParentCounts := ⟨k + 1, 0, 0, k⟩

/-- The order bound is attained with axial index one. -/
theorem adjacentWitness_indices (k : ℕ) :
    (adjacentWitness k).order = 2 * k + 1 ∧
    (adjacentWitness k).angular (2 * (k : ℤ)) (2 * ((k : ℤ) + 1)) = 0 ∧
    (adjacentWitness k).axial = 1 := by
  simp only [adjacentWitness, order, angular, axial, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  exact ⟨by ring, by ring, by ring⟩

/-- Exact first order at which these phase labels allow an angular mean
with nonzero axial index. -/
theorem isLeast_order_adjacent (k : ℕ) :
    IsLeast {j | ∃ c : ParentCounts, c.order = j ∧
      c.angular (2 * (k : ℤ)) (2 * ((k : ℤ) + 1)) = 0 ∧ c.axial ≠ 0} (2 * k + 1) := by
  obtain ⟨ho, hang, hax⟩ := adjacentWitness_indices k
  refine ⟨⟨adjacentWitness k, ho, hang, ne_of_eq_of_ne hax one_ne_zero⟩, ?_⟩
  rintro _ ⟨c, rfl, hc, ha⟩
  exact minimum_order_adjacent k c hc ha

/-- The lower bound for angular indices two and four. -/
theorem minimum_order_two_four (c : ParentCounts)
    (hang : c.angular 2 4 = 0) (hax : c.axial ≠ 0) : 3 ≤ c.order :=
  minimum_order_adjacent 1 c hang hax

/-- The lower bound for angular indices six and eight. -/
theorem minimum_order_six_eight (c : ParentCounts)
    (hang : c.angular 6 8 = 0) (hax : c.axial ≠ 0) : 7 ≤ c.order :=
  minimum_order_adjacent 3 c hang hax

/-- Below order seven the angular mean has zero axial index. -/
theorem axial_zero_before_seven (c : ParentCounts)
    (hang : c.angular 6 8 = 0) (horder : c.order ≤ 6) : c.axial = 0 := by
  by_contra h
  have := minimum_order_six_eight c hang h
  omega

/-- The first angular mean of nonzero axial index for the `(2,1),(4,1)` pair. -/
def cubicWitness : ParentCounts := adjacentWitness 1

/-- The witness attains order three with axial index one. -/
theorem cubicWitness_indices :
    cubicWitness.order = 3 ∧ cubicWitness.angular 2 4 = 0 ∧
      cubicWitness.axial = 1 :=
  adjacentWitness_indices 1

/-- The first angular mean of nonzero axial index for the `(6,1),(8,1)` pair. -/
def seventhOrderWitness : ParentCounts := adjacentWitness 3

/-- The witness attains order seven with axial index one. -/
theorem seventhOrderWitness_indices :
    seventhOrderWitness.order = 7 ∧ seventhOrderWitness.angular 6 8 = 0 ∧
      seventhOrderWitness.axial = 1 :=
  adjacentWitness_indices 3

end ParentCounts

end Mettapedia.FluidDynamics.NavierStokes.HelicalPhaseSelection
