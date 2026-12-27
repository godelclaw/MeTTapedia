import MettapediaFourColor.LocalPortDiamondRise

/-!
# A binary column for the doubling inequality
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

namespace Binary

/-- The order follows the adders A+B, T+A, B+C, L+M, B+B, E+B. -/
structure Carries where
  t : ℕ
  l : ℕ
  m : ℕ
  first : ℕ
  e : ℕ
  second : ℕ

abbrev start : Carries := ⟨0,0,0,0,0,0⟩

def Bits (i : Carries) :=
  i.t ≤ 1 ∧ i.l ≤ 1 ∧ i.m ≤ 1 ∧ i.first ≤ 1 ∧ i.e ≤ 1 ∧ i.second ≤ 1

def delta (i : Carries) : ℤ :=
  (i.t : ℤ) + i.l + i.m + i.first - i.e - i.second

def Range (i : Carries) := 0 ≤ delta i ∧ delta i ≤ 2

def left (i : Carries) (a b c : ℕ) :=
  (a + b + i.t) + a + i.l + (b + c + i.m) + i.first

def right (i : Carries) (b : ℕ) := (b + b + i.e) + b + i.second

def next (i : Carries) (a b c : ℕ) : Carries :=
  let t := a + b + i.t
  let l := t % 2 + a + i.l
  let m := b + c + i.m
  let e := b + b + i.e
  ⟨t / 2,l / 2,m / 2,(l % 2 + m % 2 + i.first) / 2,e / 2,(e % 2 + b + i.second) / 2⟩

def Agree (i : Carries) (a b c : ℕ) :=
  left i a b c % 2 = right i b % 2

variable {i : Carries} {a b c : ℕ}

theorem next_bits (ok : Bits i) (x : a ≤ 1) (y : b ≤ 1) (z : c ≤ 1) :
    Bits (next i a b c) := by
  unfold Bits at *
  dsimp only [next]
  omega

/-- This is the single-column statement of the three Boolean challenges.
The truth of the arithmetic statement is checked here independently. -/
theorem column (ini : Range i) (ok : Agree i a b c)
    (x : a ≤ 1) (y : b ≤ 1) (z : c ≤ 1) :
    Range (next i a b c) ∧
    2 * (a : ℤ) + c + delta i = b + 2 * delta (next i a b c) := by
  simp only [Range,delta,next,Agree,left,right] at *
  omega

theorem advance :
    let j := next i (a % 2) (b % 2) (c % 2)
    left j (a / 2) (b / 2) (c / 2) = left i a b c / 2 ∧
    right j (b / 2) = right i b / 2 := by
  dsimp only [next,left,right]
  omega

theorem low (eq : left i a b c = right i b) : Agree i (a % 2) (b % 2) (c % 2) := by
  unfold Agree
  simp only [left,right] at *
  omega

end Binary

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
