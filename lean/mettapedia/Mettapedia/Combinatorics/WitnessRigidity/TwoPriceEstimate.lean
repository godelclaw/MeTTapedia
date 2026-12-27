import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceEquality

/-!
# A single square with fifteen choices absorbs every rounding loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

theorem long {u : ℕ} (min : 6 ≤ u) : Good u (3*2^(u-2)) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases small : u < 9
    · interval_cases u <;> unfold Good Estimate <;> decide
    obtain ⟨v,rfl⟩ : ∃ v, u = v+3 := ⟨u-3,by omega⟩
    rw [show v+3-2 = v-2+3 by omega,pow_add,← mul_assoc]
    exact (ih v (by omega) (by omega)).grow (show Estimate 3 0 (2^3) by unfold Estimate; decide)

theorem loss (u : ℕ) : (13 * (8 * 3^u))^4 < (H (2*u))^4 * (15^4 * 13^u) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases small : u < 3
    · interval_cases u <;> decide
    obtain ⟨v,rfl⟩ : ∃ v, u = v+3 := ⟨u-3,by omega⟩
    rw [mul_add,show 2*3=3*2 by decide,shift,pow_add,pow_add,← mul_assoc 8,← mul_assoc 13,
      mul_pow _ (3^3),mul_pow _ (2^2)]
    calc
      _ < H (2*v)^4 * (15^4 * 13^v) * ((2^2)^4 * 13^3) :=
        Nat.mul_lt_mul_of_lt_of_le (ih v (by omega)) (by decide) (by decide)
      _ = _ := by ring

theorem absorb {u z : ℕ} (up : 15^4 * 13^u ≤ 13^4 * z^4) : Good u z := by
  have cmp := (loss u).trans_le (Nat.mul_le_mul_left _ up)
  suffices h : 8 * 3^u < H (2*u)*z from ⟨h.le,fun e => (h.ne e).elim⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := 13^4)
  rw [← mul_pow, mul_pow (H _),mul_left_comm _ (H (2*u)^4)]
  exact cmp

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
