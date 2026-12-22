import Mettapedia.Combinatorics.WitnessRigidity.SliceExterior
import Mettapedia.Combinatorics.WitnessRigidity.SliceTransfer
import Mettapedia.Combinatorics.WitnessRigidity.PaletteFrame

/-!
# Translating a ternary acceptance test

On sign rows the legality test is constant. Shift every first coordinate
by one. Multiplying the shifted test by the product of the original
first coordinates produces a function of maximal observation degree.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Slice
open Finset Lift Palette Observation

def shifted (p : F × F) : F := p.1 * letter (p.1+1,p.2)

theorem shifted_detect : Detects (Set.range readBit) shifted 4 := by
  obtain ⟨μ,o,pos⟩ := letter_detect
  have eq : shifted + letter =
      fun p => (1 + p.1) + (p.1 - 1) * (p.2 * p.2) := by
    funext p
    revert p
    decide
  have X : (fun p : F × F => p.1) ∈ power (Set.range readBit) 1 :=
    observe ⟨true,rfl⟩
  have Y : (fun p : F × F => p.2) ∈ power (Set.range readBit) 1 :=
    observe ⟨false,rfl⟩
  have l : (fun p : F × F => 1 + p.1) ∈ power (Set.range readBit) 1 :=
    (power _ _).add_mem (constant (1 : F)) X
  have r : (fun p : F × F => p.1 - 1) ∈ power (Set.range readBit) 1 :=
    (power (Set.range readBit) 1).sub_mem X (constant (1 : F))
  have small : shifted + letter ∈ power (Set.range readBit) 3 := by
    rw [eq]
    have U := multiply r (multiply Y Y)
    have B := (power (Set.range readBit) 3).add_mem (power_mono (by decide : 1 ≤ 3) l) U
    exact B
  have g := o.vanish (by decide : 3 < 4) small
  refine ⟨μ,o,fun z => pos ?_⟩
  simp only [pair,Pi.add_apply,mul_add,sum_add_distrib] at g z ⊢
  rwa [z,zero_add] at g

variable {I Y : Type*} [Fintype I] {P : Input I → Y}

def mask (w : I → F × F) : F := ∏ i, (w i).1

theorem mask_power (I : Type*) [Fintype I] :
    mask ∈ power (cells I) (Fintype.card I) := by
  have h := product univ (fun i (w : I → F × F) => (w i).1) (fun _ => 1)
    (V := cells I) (fun i _ => observe ⟨i,readBit true,⟨true,rfl⟩,rfl⟩)
  rw [sum_const_nat (fun _ _ => rfl),mul_one,card_univ] at h
  exact h

theorem support {w : I → F × F} (h : mask w ≠ 0) : unpack w ∈ legal I := by
  intro i e
  exact False.elim (h (prod_eq_zero (mem_univ i) e))

open Classical in
def accepts (P : Input I → Y) (f : Y → F) :=
  ∀ p, f (P p) = if p ∈ legal I then 1 else 0

def step (I : Type*) : Input I := (fun _ => 1,0)

theorem shifted_eq {f : Y → F} (a : accepts P f) :
    (fun w => mask w * f (P (step I + unpack w))) =
    tensor (fun _ : I => shifted) := by
  ext w
  have e : f (P (step I + unpack w)) = ∏ i, letter ((w i).1+1,(w i).2) := by
    rw [a]
    simp only [letter,Fintype.prod_boole,legal,Set.mem_ofPred,Valid,step,unpack,
      Prod.fst_add,Prod.snd_add,Pi.add_apply,Pi.zero_apply,add_zero,add_comm]
  rw [e]
  simp only [mask,tensor,shifted,prod_mul_distrib]

theorem translated {f : Y → F} (a : accepts P f) {k : ℕ}
    (mem : (fun w => mask w * f (P (step I + unpack w))) ∈ power (cells I) k) :
    4 * Fintype.card I ≤ k := by
  classical
  rw [shifted_eq a] at mem
  have h := Detects.tensor_lower (X := fun _ : I => F × F)
    (V := fun _ => Set.range readBit) (f := fun _ => shifted) (d := fun _ => 4)
    (fun _ => shifted_detect)
  simpa [mul_comm] using h.lower mem

end Mettapedia.Combinatorics.WitnessRigidity.Slice
