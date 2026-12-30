import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorComplete

/-!
# Rounding the target scale uniformly in the population and cap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

open Real

variable {x y ε c : ℝ}


theorem scale_round (hb : 6 ≤ b) (hm : unitSize b ^ 6 ≤ m) :
    ∃ s : ℕ, unitSize b ^ 2 ≤ s ∧ m ≤ (unitSize b*s)^2 ∧
      (b:ℝ)*(unitSize b*s) ≤ (b+1:ℝ)*√m := by
  let U := unitSize b
  have hb' : 0 < b := by omega
  have hu : 0 < (U:ℝ) := by exact_mod_cast unit_pos hb'
  have hg : U^2 ≤ √(m:ℝ)/U := by
    apply (le_div_iff₀ hu).mpr
    apply Real.le_sqrt_of_sq_le
    rw [← pow_succ,← pow_mul]
    exact_mod_cast hm
  let s := ⌈√(m:ℝ)/U⌉₊
  have ht : √(m:ℝ)/U ≤ s := Nat.le_ceil _
  have hs : (s:ℝ) < √(m:ℝ)/U + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : b ≤ U := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (cells_pos hb'))
  have hl : (b:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast he.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hf := (le_div_iff₀ hu).mp (hl.trans hg)
  have hp : (U:ℝ)*s < √m + U := by
    have := (lt_div_iff₀ hu).mp (show (s:ℝ)-1 < √m/U by linarith)
    linarith
  refine ⟨s,by exact_mod_cast hg.trans ht,?_,?_⟩
  · have hh := (Real.sqrt_le_iff.mp ((div_le_iff₀ hu).mp ht)).2
    rw [mul_comm] at hh
    exact_mod_cast hh
  change (b:ℝ)*(U*s) ≤ _
  linarith [mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α := ℝ) b)]

theorem rate (hb : (6:ℝ) ≤ x) (he : 35 ≤ ε*x) (hy : 0 ≤ y) :
    (x+29)*(x+1)*y ≤ x^2*((1+ε)*y) := by
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hy
  nlinarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
