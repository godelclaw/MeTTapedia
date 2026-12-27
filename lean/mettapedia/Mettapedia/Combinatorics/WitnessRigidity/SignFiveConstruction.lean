import Mettapedia.Combinatorics.WitnessRigidity.SignFiveLower

/-!
# Fourteen rational matrices from the five-letter identity of ChihweiLHBird
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignFive
open Finset SignProduct
open scoped Classical

variable {I : Type*} [Fintype I]

inductive Mark
  | a
  | b
  | c

open Mark

def value : Mark → Word
  | a => w
  | b => sign + w
  | c => sign - w

theorem good (s : Mark) : Good (value s) := by
  cases s <;> unfold Good <;> decide +kernel

/-- OpenGoat E3413609, with the six corrections written first. -/
def letters : Fin 14 → Fin 5 → Mark :=
  ![![a,a,a,a,a],
    ![a,b,a,a,a],
    ![a,a,b,b,a],
    ![a,a,c,c,a],
    ![b,a,a,a,b],
    ![c,a,a,a,c],
    ![b,b,b,c,b],
    ![b,b,c,b,b],
    ![c,c,b,b,b],
    ![c,c,c,c,b],
    ![b,c,b,b,c],
    ![c,b,b,c,c],
    ![c,b,c,b,c],
    ![b,c,c,c,c]]

def scalar : Fin 14 → ℚ := ![-1,1,-1/2,-1/2,1/2,1/2,1/8,1/8,1/8,1/8,1/8,1/8,1/8,1/8]

def multiplier (m : Fin 14) (j : Fin 5) : ℚ := if j = 0 then scalar m else 1

def solution (m : Fin 14) : Weights := full fun j => lift (multiplier m j) (value (letters m j))

theorem nonzero (m : Fin 14) (i k : Slot) : solution m i k ≠ 0 := by
  simp only [solution,full,Matrix.of_apply]
  split
  · apply (good _).support
    unfold multiplier
    split
    · fin_cases m <;> decide +kernel
    exact one_ne_zero
  exact one_ne_zero

theorem read (j : Fin 5) (m : Fin 14) :
    localWord solution j m = multiplier m j • value (letters m j) := by
  rw [localWord,solution,block_full]
  exact (good _).lift_letter _

end Mettapedia.Combinatorics.WitnessRigidity.SignFive
