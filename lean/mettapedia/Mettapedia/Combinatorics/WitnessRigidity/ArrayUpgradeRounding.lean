import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeAllowance

/-!
# Explicit scale conditions for square and cube root rounding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


open Real

theorem rounded {ε : ℝ} (he : 0 < ε) (hm : 0 < m)
    (hx : 1 ≤ (ε/12)^3*√m) (hy : 16 ≤ ε*√m) :
    ∃ b t : ℕ, 0 < t ∧ m ≤ t^3 ∧ 2*m ≤ b^2 ∧
      ((b+1+6*t:ℕ):ℝ) ≤ (√2+ε)*√m := by
  let b := ⌈√2 * √m⌉₊
  let t := ⌈ε/12 * √m⌉₊
  have hb : √2 * √m ≤ b := Nat.le_ceil _
  have ht : ε/12 * √m ≤ t := Nat.le_ceil _
  have hs : (√(m:ℝ))^2 = m := Real.sq_sqrt (by positivity)
  have hc : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht
  refine ⟨b,t,by exact_mod_cast hc,?_,?_,?_⟩
  · have hh : (m:ℝ) ≤ (t:ℝ)^3 := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 3)
      calc
        _ ≤ ((ε/12)^3*√m)*m := le_mul_of_one_le_left (by positivity) hx
        _ = _ := by rw [mul_pow, pow_succ (√(m:ℝ)), hs]; ring
    exact_mod_cast hh
  · have hh := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow,Real.sq_sqrt (by positivity),hs] at hh
    exact_mod_cast hh
  have hb' : (b:ℝ) < √2*√m+1 := Nat.ceil_lt_add_one (by positivity)
  have ht' : (t:ℝ) < ε/12*√m+1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
