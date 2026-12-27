import Mettapedia.Combinatorics.WitnessRigidity.ProfileCounting
import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverSplice

/-!
# Pairwise oscillation without denominators

Nonnegative counts can both vanish. A one-sided comparison avoids any
need for strict positivity, including inside the telescoping step.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourBias
open Finset DynamicCover Profile
open scoped Classical

variable {V Ω : Type*}

def Near (e a b : ℝ) := a-b ≤ e*(a+b)

def Bias (e : ℝ) (w : Colour → ℝ) := ∀ i j, Near e (w i) (w j)

variable {e f a b c : ℝ}

theorem Near.refl (a : ℝ) : Near 0 a a := by simp [Near]

theorem Near.trivial (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 1 ≤ e) : Near e a b := by
  apply le_trans _ (mul_le_mul_of_nonneg_right he (add_nonneg ha hb))
  linarith

theorem Near.weaken (h : Near e a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (le : e ≤ f) :
    Near f a b :=
  le_trans h (mul_le_mul_of_nonneg_right le (add_nonneg ha hb))

theorem Near.cancel (h : Near e (c*a) (c*b)) (hc : 0 < c) : Near e a b := by
  unfold Near at h ⊢
  rwa [← mul_sub,← mul_add,mul_left_comm,mul_le_mul_iff_right₀ hc] at h

theorem Near.chain (h : Near e a b) (k : Near f b c)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f) :
    Near (e+f) a c := by
  by_cases large : 1 ≤ f
  · exact trivial ha hc (by linarith)
  unfold Near at *
  by_cases lt : a ≤ c
  · exact (sub_nonpos.mpr lt).trans (mul_nonneg (add_nonneg he hf) (add_nonneg ha hc))
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-f by linarith)
  have q := mul_le_mul_of_nonneg_left k (show 0 ≤ 1+e by linarith)
  have z := mul_nonneg (mul_nonneg he hf) (sub_nonneg.mpr (le_of_not_ge lt))
  linarith only [p,q,z]

theorem Near.plus (h : Near e a b) (he : 0 ≤ e) (hc : 0 ≤ c) :
    Near e (c+a) (c+b) := by
  unfold Near at *
  linarith only [h,mul_nonneg he hc]

theorem Near.third (h : Near e a b) (he : 0 ≤ e) (le : a+b ≤ c) :
    Near (e/3) (c+a) (c+b) := by
  unfold Near at *
  linarith only [h,mul_le_mul_of_nonneg_left le he]

end Mettapedia.Combinatorics.WitnessRigidity.ColourBias
