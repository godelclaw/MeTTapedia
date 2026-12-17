import Mettapedia.Combinatorics.WitnessRigidity.PaletteSparse

/-!
# The exact observation degree per site
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

open Observation

def letter (p : F × F) : F := if p.1 = 0 → p.2 = 0 then 1 else 0
def readBit (b : Bool) (p : F × F) := if b then p.1 else p.2

set_option maxHeartbeats 800000 in
theorem letter_detect : Detects (Set.range readBit) letter 4 := by
  refine ⟨fun _ => 1,?_,by decide⟩
  intro n hn u h
  choose b e using h
  rw [← funext e]
  change pair (fun _ => (1 : F)) (fun x => ∏ i, readBit (b i) x) = 0
  interval_cases n
  · rw [show (fun x => ∏ i, readBit (b i) x) = (fun _ => 1) by simp]
    decide
  · simp only [Fin.prod_univ_one]
    generalize b 0 = a
    revert a
    decide
  · simp only [Fin.prod_univ_two]
    generalize b 0 = a
    generalize b 1 = c
    revert a c
    decide
  · simp only [Fin.prod_univ_three]
    generalize b 0 = a
    generalize b 1 = c
    generalize b 2 = d
    revert a c d
    decide

variable {I : Type*}

def unpack (w : I → F × F) : Input I := (fun i => (w i).1,fun i => (w i).2)

def cells (I : Type*) : Set ((I → F × F) → F) :=
  localReads (X := fun _ : I => F × F) (fun _ => Set.range readBit)

theorem local_detect [Fintype I] [DecidableEq I] :
    Detects (cells I) (tensor (X := fun _ : I => F × F) (fun _ => letter)) (Fintype.card I * 4) := by
  simpa [cells] using Detects.tensor_lower (X := fun _ : I => F × F)
    (V := fun _ => Set.range readBit) (f := fun _ => letter) (d := fun _ => 4)
    (fun _ => letter_detect)

theorem letters_value [Fintype I] (w : I → F × F) :
    tensor (fun _ : I => letter) w = 1 ↔ Valid (unpack w).1 (unpack w).2 := by
  constructor
  · intro h i g
    by_contra n
    have d := prod_eq_zero (s := univ) (f := fun i => letter (w i)) (mem_univ i)
      (by simp [letter,show (w i).1 = 0 from g,show (w i).2 ≠ 0 from n])
    exact one_ne_zero (h.symm.trans d)
  intro h
  apply prod_eq_one
  intro i _
  simp only [letter,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  exact h i

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
