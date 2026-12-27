import Mettapedia.Combinatorics.WitnessRigidity.SignProductLift

/-!
# Two different secant lines through the same sign vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

def w : Word := ![-5,-3,2,2,-3,-5]

def v : Word := ![-3,-5,2,2,-3,-5]

inductive Symbol
  | base
  | plus
  | minus
  | left
  | right

def word : Symbol → Word
  | .base => w
  | .plus => w + sign
  | .minus => w - sign
  | .left => v + sign
  | .right => v - sign

theorem word_good (s : Symbol) : Good (word s) := by
  cases s <;> unfold Good <;> decide +kernel

open Symbol

/-- A parity tetrahedron, a cancelling pair and a correction, followed
by two terms that use the second line in the first block. -/
def pattern : Fin 9 → Fin 4 → Symbol :=
  ![![minus,plus,plus,plus],
    ![plus,plus,minus,minus],
    ![plus,minus,plus,minus],
    ![minus,minus,minus,plus],
    ![base,plus,plus,base],
    ![base,minus,minus,base],
    ![base,base,base,minus],
    ![left,base,base,base],
    ![right,base,base,base]]

def coefficient : Fin 9 → ℚ := ![-1/4,1/4,1/4,-1/4,1/2,1/2,-1,-1/2,1/2]

theorem coefficient_ne (m : Fin 9) : coefficient m ≠ 0 := by
  fin_cases m <;> decide +kernel

def scale (m : Fin 9) (j : Fin 4) : ℚ := if j = 0 then coefficient m else 1

def exampleMatrix (m : Fin 9) : Weights :=
  full fun j => lift (scale m j) (word (pattern m j))

theorem all_nonzero (m : Fin 9) (i k : Slot) : exampleMatrix m i k ≠ 0 := by
  simp only [exampleMatrix,full,Matrix.of_apply]
  split
  · apply (word_good _).support
    unfold scale
    split
    · exact coefficient_ne m
    exact one_ne_zero
  exact one_ne_zero

theorem read_matrix (j : Fin 4) (m : Fin 9) :
    localWord exampleMatrix j m = scale m j • word (pattern m j) := by
  rw [localWord,exampleMatrix,block_full]
  exact (word_good _).lift_letter _

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
