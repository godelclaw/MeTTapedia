import Mettapedia.Combinatorics.WitnessRigidity.ServicePooled

/-!
# Rational power certificates on the two load distributions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


def upperTilt (u : ℚ) : ℚ :=
  u * (if u = 216 then 10120366 else if u = 270 then 10102738 else
    if u = 1080 then 9993912 else 9905342) / 10000000

theorem upperTilt_support (x : Word) :
    load cyclic x = 216 ∨ load cyclic x = 270 ∨ load cyclic x = 1080 ∨ load cyclic x = 3375 := by
  have hh : ∀ a b c : Symbol,
      raw cyclic (triple (a,b,c)) = 216 ∨
      raw cyclic (triple (a,b,c)) = 270 ∨
      raw cyclic (triple (a,b,c)) = 1080 ∨
      raw cyclic (triple (a,b,c)) = 3375 := by
    decide
  obtain ⟨⟨a,b,c⟩,rfl⟩ := triple.surjective x
  rw [load_raw]
  rcases hh a b c with h|h|h|h <;> rw [h] <;> norm_num

theorem upperTilt_positive (x : Word) : 0 ≤ upperTilt (load cyclic x) := by
  rcases upperTilt_support x with h|h|h|h <;> rw [h] <;> norm_num [upperTilt]

theorem upperTilt_powers (x : Word) :
    load cyclic x ^ 127 * 999 ≤ upperTilt (load cyclic x) ^ 128 := by
  rcases upperTilt_support x with h|h|h|h <;> rw [h] <;> norm_num [upperTilt]

theorem upperTilt_mass :
    (∑ x, upperTilt (load cyclic x)) = 19683 * (7289113214/7290000000) := by
  rw [cyclic_histogram]
  norm_num [upperTilt]

def lowerTilt (u : ℚ) : ℚ :=
  u * (if u = 216 then 9881067 else if u = 540 then 9952054 else
    if u = 1350 then 10023552 else 10095563) / 10000000

theorem lowerTilt_support (x : Word) :
    load pureB x = 216 ∨ load pureB x = 540 ∨ load pureB x = 1350 ∨ load pureB x = 3375 := by
  have hh : ∀ a b c : Symbol,
      raw pureB (triple (a,b,c)) = 216 ∨
      raw pureB (triple (a,b,c)) = 540 ∨
      raw pureB (triple (a,b,c)) = 1350 ∨
      raw pureB (triple (a,b,c)) = 3375 := by
    decide
  obtain ⟨⟨a,b,c⟩,rfl⟩ := triple.surjective x
  rw [load_raw]
  rcases hh a b c with h|h|h|h <;> rw [h] <;> norm_num

theorem lowerTilt_positive (x : Word) : 0 ≤ lowerTilt (load pureB x) := by
  rcases lowerTilt_support x with h|h|h|h <;> rw [h] <;> norm_num [lowerTilt]

theorem lowerTilt_powers (x : Word) :
    load pureB x ^ (128+1) ≤ lowerTilt (load pureB x) ^ 128 * 999 := by
  rcases lowerTilt_support x with h|h|h|h <;> rw [h] <;> norm_num [lowerTilt]

theorem lowerTilt_mass :
    (∑ x, lowerTilt (load pureB x)) = 19683 * (7289892223/7290000000) := by
  rw [pure_histogram]
  norm_num [lowerTilt]

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
