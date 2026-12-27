import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceEquality

/-!
# Strict monotonicity and equality in the size comparison
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

theorem strict {a b : ℕ} (h : a < b) : H a < H b := by
  refine lt_of_lt_of_le ?_ (mono (a+1) b h)
  have low : H (a%3) < H (a%3+1) := by
    have r : a%3 < 3 := by omega
    interval_cases a%3 <;> decide
  have cmp := Nat.mul_lt_mul_of_pos_right low (by positivity : 0 < 2^(a/3))
  rw [← shift,← shift,Nat.mod_add_div,show a%3+1+3*(a/3) = a+1 by omega] at cmp
  exact cmp

theorem Estimate.price {u k z n : ℕ} (p : Estimate u k z) (le : 2*u+3*k ≤ n) :
    8 * (3^(u+k)*2^k) ≤ H n * z ∧
    (8 * (3^(u+k)*2^k) = H n * z → u ≤ 2 ∧ n = 2*u+3*k) := by
  have start := Nat.mul_le_mul_right (2^k) p.1
  rw [mul_assoc, mul_right_comm (H _),← shift] at start
  have mid := Nat.mul_le_mul_right z (mono _ _ le)
  refine ⟨start.trans mid,?_⟩
  intro eq
  have right := le_antisymm start (mid.trans_eq eq.symm)
  have pos : 0 < z := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (by positivity : 0 < 8 * 3^(u+k)) p.1)
  rw [shift,← mul_assoc,mul_right_comm (H _)] at right
  refine ⟨p.2 (Nat.eq_of_mul_eq_mul_right (by positivity) right),?_⟩
  by_contra ne
  exact (Nat.mul_lt_mul_of_pos_right (strict (lt_of_le_of_ne le (Ne.symm ne))) pos).not_ge
    (eq.symm.trans_le start)

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
