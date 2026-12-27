import Mettapedia.Combinatorics.WitnessRigidity.MaskUniqueTerms
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Precisely which partitions can disappear in a given characteristic
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {R : Type*} [CommRing R]

omit [Fintype I] [DecidableEq I] in
theorem weight_zero (R : Type*) [CommRing R] (p : Parts I) :
    (weight p : R) = 0 ↔ (p.card.factorial : R) = 0 := by
  let z := ∏ b ∈ p, signBlock ℤ b
  have a : z * z = (1:ℤ) := by
    rw [show z = ∏ b ∈ p, signBlock ℤ b from rfl,← prod_mul_distrib]
    apply prod_eq_one
    intro b _
    rw [signBlock,← mul_pow]
    simp
  have d : (z : R) * (z : R) = 1 := by rw [← Int.cast_mul,a,Int.cast_one]
  rw [weight,Int.cast_mul,Int.cast_natCast]
  change (p.card.factorial : R) * (z : R) = 0 ↔ _
  constructor
  · intro h
    simpa only [mul_assoc,d,mul_one,zero_mul] using congrArg (· * (z : R)) h
  exact fun h => by rw [h,zero_mul]

theorem characteristic (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] (m : ℕ)
    [CharP R m] :
    support R I = (families I).filter fun b => ¬m ∣ b.card.factorial := by
  ext p
  rw [support,mem_filter,mem_filter]
  exact and_congr_right fun _ => not_congr ((weight_zero R p).trans (CharP.cast_eq_zero_iff R m _))

theorem prime (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] (m : ℕ)
    [CharP R m] (h : Nat.Prime m) :
    support R I = (families I).filter fun b => b.card < m := by
  ext p
  rw [characteristic R I m,mem_filter,mem_filter,h.dvd_factorial,not_le]

theorem characteristic_zero (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    [CharZero R] : support R I = families I := by
  ext p
  rw [support,mem_filter]
  exact and_iff_left_of_imp fun _ => mt (weight_zero R p).mp
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
