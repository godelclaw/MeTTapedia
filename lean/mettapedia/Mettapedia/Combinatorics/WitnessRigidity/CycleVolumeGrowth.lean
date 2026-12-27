import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumePaths

/-!
# From exact counts on an even cycle to a uniform exponential bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}

variable {k B : ℕ}

structure Growth (k B : ℕ) : Prop where
  step : B ≤ 16
  square : B ≤ k * 6
  six : B^6 * 3^4 ≤ (k * 2^6)^4

theorem Growth.large (h : Growth k B) (n : ℕ) (len : 6 ≤ n) :
    B^n * 3^4 ≤ (k * 2^n)^4 := by
  induction n, len using Nat.le_induction with
  | base => exact h.six
  | succ n _ ih =>
    rw [pow_succ,pow_succ (2:ℕ),← mul_assoc k, mul_pow _ 2]
    calc
      _ = (B^n * 3^4) * B := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul ih h.step

theorem Growth.even (h : Growth k B) (n : ℕ) (len : 3 ≤ n+1)
    (ev : (n+1) % 2 = 0) : B^(n+1) ≤ (k * (counts n).1)^4 := by
  by_cases small : n = 3
  · subst n
    exact Nat.pow_le_pow_left h.square 4
  have large := h.large (n+1) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 3^4 by decide)
  rw [← mul_pow,mul_assoc,mul_comm (counts n).1,returns ev]
  exact large.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

structure Scheme (O : Colour → Colour → Prop) (B : ℕ) where
  A : Type
  fi : Fintype A
  letter : A → Colour
  mark : A → Colour
  pick : ∀ i j, O (mark i) (letter j) ↔ i = j
  obs : Local O
  rate : Growth (Fintype.card A) B

attribute [instance] Scheme.fi

def lists : Scheme Exclusion 12 where
  A := Bool
  fi := inferInstance
  letter := shade 2
  mark := fun i => shade 2 (!i)
  pick := twin 2
  obs := exclusion
  rate := by rw [Fintype.card_bool]; constructor <;> decide

def singletons : Scheme Eq 16 where
  A := Colour
  fi := inferInstance
  letter := id
  mark := id
  pick := fun _ _ => Iff.rfl
  obs := equality
  rate := by rw [show Fintype.card Colour = 3 by simp [Colour]]; constructor <;> decide

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
