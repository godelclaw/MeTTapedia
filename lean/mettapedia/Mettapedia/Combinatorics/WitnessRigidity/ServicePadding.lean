import Mettapedia.Combinatorics.WitnessRigidity.ServiceNeighbors

/-!
# Placing a feasible integer strictly between two padded prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset
open scoped Classical BigOperators

noncomputable section


theorem integer_padding {a b H m : ℚ} (hb : 0 ≤ b) (ha : b < a)
    (hH : 1 < H) (hm : 0 ≤ m) (hmH : m < H) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ, m^(n+1) < k ∧ b*H^n < k ∧ (k : ℚ) < a*H^n := by
  let c := (a+b)/2
  have hc : b < c := by unfold c;linarith
  have hc' : c < a := by unfold c;linarith
  have hp := hb.trans_lt hc
  have hpos : 0 < H := by linarith
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1/(a-c)) hH
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos hp hpos)
    (show m/H < 1 by rw [div_lt_one hpos]; exact hmH)
  refine ⟨max i j,fun n hn => ?_⟩
  have hn₁ : 1/(a-c) < H^n :=
    hi.trans_le (pow_le_pow_right₀ hH.le ((le_max_left _ _).trans hn))
  have hn₂ : (m/H)^(n+1) < c/H :=
    (pow_le_pow_of_le_one (div_nonneg hm hpos.le) (by rw [div_le_one hpos];exact hmH.le)
      (by omega : j ≤ n+1)).trans_lt hj
  rw [div_pow,pow_succ H,div_lt_div_iff₀ (by positivity) hpos,← mul_assoc] at hn₂
  have hl := lt_of_mul_lt_mul_right hn₂ hpos.le
  let k := ⌊c*H^n⌋₊+1
  have hk : c*H^n < (k : ℚ) := by simpa [k] using Nat.lt_floor_add_one (c*H^n)
  refine ⟨k,hl.trans hk,(mul_lt_mul_of_pos_right hc (by positivity)).trans hk,?_⟩
  have hf := Nat.floor_le (show 0 ≤ c*H^n by positivity)
  have he := (div_lt_iff₀ (sub_pos.mpr hc')).mp hn₁
  unfold k
  rw [Nat.cast_add,Nat.cast_one]
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
