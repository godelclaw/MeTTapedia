import Mettapedia.Combinatorics.WitnessRigidity.PeelTable

/-!
# Relabelling subsets in a Boolean truth table

An index is the binary mask of a subset. The set of indices is itself
stored as a natural number. Counting selected input rows gives an
independent reference set for a completeness check on an entire layer.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut
open PeelTable Finset

variable {α : Type*} {n i a : ℕ}

def unionBits (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| unionBits f xs

theorem unionBits_iff (f : α → ℕ) (xs : List α) (j : ℕ) :
    (unionBits f xs).testBit j = true ↔ ∃ x ∈ xs, (f x).testBit j = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih =>
    simp only [unionBits, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    grind

def bits (b : Fin n → Bool) :=
  unionBits (fun i : Fin n => if b i then 2^i.val else 0) (List.finRange n) % 2^n

theorem bits_lt (b : Fin n → Bool) : bits b < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem bits_at (b : Fin n → Bool) (i : Fin n) : (bits b).testBit i = b i := by
  rw [Bool.eq_iff_iff, bits, Nat.testBit_mod_two_pow, Bool.and_eq_true, unionBits_iff]
  constructor
  · rintro ⟨_, j, _, h⟩
    split at h
    · rename_i e
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      rwa [← Fin.ext h]
    · simp at h
  · exact fun h => ⟨decide_eq_true i.isLt, i, List.mem_finRange i, by simp [h]⟩

theorem stripe_agrees (ha : a < 2^n) (hi : i < n) :
    (stripe i n).testBit a = a.testBit i := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases h : a < 2^n
    · rw [stripe_low h]
      split
      · subst i
        exact (Nat.testBit_lt_two_pow h).symm
      · exact ih h (by omega)
    rw [pow_succ] at ha
    let x := a - 2^n
    have e : a = x + 2^n := by dsimp [x]; omega
    have lt : x < 2^n := by dsimp [x]; omega
    rw [e, stripe_upper lt]
    split
    · subst i
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt]
      rfl
    · have l : i < n := by omega
      have z := Nat.testBit_mod_two_pow (x + 2^n) n i
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt lt, decide_eq_true l, Bool.true_and] at z
      exact (ih lt l).trans z

def atLeast (n k : ℕ) :=
  many (n+2) (fun i => stripe i n) (ones n) n k

theorem atLeast_bits (b : Fin n → Bool) (k : ℕ) (h : k ≤ n+1) :
    (atLeast n k).testBit (bits b) = true ↔ k ≤ (univ.filter fun i => b i).card := by
  rw [atLeast, many_iff _ (ones_bit (bits_lt b)) (by omega)]
  suffices (univ.filter fun i => b i).card =
      tally (fun j => stripe j n) (bits b) n by rw [this]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt, by
      rw [stripe_agrees (bits_lt b) i.isLt, bits_at]
      exact (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ e => Fin.ext e
  · intro j hj
    obtain ⟨hj, hit⟩ := mem_filter.mp hj
    have hlt := mem_range.mp hj
    refine ⟨⟨j,hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [← bits_at b ⟨j,hlt⟩]
    rw [stripe_agrees (bits_lt b) hlt] at hit
    exact hit

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut
