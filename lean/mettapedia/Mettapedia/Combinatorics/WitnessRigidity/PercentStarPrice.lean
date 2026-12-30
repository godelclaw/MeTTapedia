import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentStars

/-!
# Linear cost of two-arm tests with separate overlap counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

theorem log_rational {a u : ℝ} {k : ℕ} (ha : 0 < a) (hu : 0 < u) (hh : a ≤ u ^ k) :
    Real.log a ≤ k * (u - 1) := by
  refine (Real.log_le_log ha hh).trans ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) (by positivity)

theorem star_price {δ : ℝ} {h r e f : ℕ} (hp : 0 < δ)
    (hu : δ^3 * (3/4)^f ≤ (armCost r e)^2 * decay^h) :
    (h : ℝ) ≤ 37500*f + 1400000*r + 1500*e - 388800 * Real.log δ := by
  have hh : 0 < decay := by norm_num [decay]
  have hw := Real.log_le_log (by positivity) hu
  unfold armCost at hw
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at hw
  push_cast at hw
  have h₁ := log_rational (u := 25241/25000) (k := 30)
    (by norm_num : (0:ℝ) < 4/3) (by norm_num) (by norm_num)
  rw [show (4/3:ℝ) = (3/4)⁻¹ by norm_num,Real.log_inv] at h₁
  have h₂ := log_rational (u := 43/40) (k := 72)
    (by norm_num : (0:ℝ) < 180) (by norm_num) (by norm_num)
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 180/179)
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hh) (Nat.cast_nonneg h)
  unfold decay at ht hw
  linarith only [hw,ht,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg f),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg e),Nat.cast_nonneg (α := ℝ) e,
    Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) f]

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {U F : Finset I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ}
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I} {h r e f : ℕ}
variable [Fintype B] [Fintype I]

/-- A skipped vertex can be charged only on the opposite color, and
only when it has two distinct active neighbors. -/
theorem skipped_on {P : Bits I → Prop}
    (hc : Corners G d P) (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hn : a ≠ c) (hP : ∀ x, P x → ArmProfile G d a c side t h r e f x)
    (hb : 0 < bulk (source G) P) :
    (h : ℝ) ≤ 37500*f + 1400000*r + 1500*e - 388800 * Real.log (bulk (source G) P) :=
  star_price hb (arm_bulk_on hc hs hl hn hP hb)

theorem skipped {P : Bits I → Prop}
    (hc : Correct G d) (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hn : a ≠ c) (hP : ∀ x, P x → ArmProfile G d a c side t h r e f x)
    (hb : 0 < bulk (source G) P) :
    (h : ℝ) ≤ 37500*f + 1400000*r + 1500*e - 388800 * Real.log (bulk (source G) P) :=
  skipped_on (corners hc _) hs hl hn hP hb

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
