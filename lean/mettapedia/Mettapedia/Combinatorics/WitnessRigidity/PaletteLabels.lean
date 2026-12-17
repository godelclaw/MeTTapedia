import Mettapedia.Combinatorics.WitnessRigidity.PaletteLetter

/-!
# Leading terms of tests for a prescribed output

Changing the target subtracts the common highest degree term of the
indicator. This gives a strict bound when the number of targets vanishes
in the field.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

open Observation

variable {X J : Type*} {V : Set (X → F)} {d : ℕ}

theorem lose_degree (f g : J → X → F) (a : ∀ i, f i ∈ power V (d+1))
    (b : ∀ i, g i ∈ power V (d+1)) (l : ∀ i, f i - g i ∈ power V d)
    (S : Finset J) : ((fun x => ∏ i ∈ S, f i x) - (fun x => ∏ i ∈ S, g i x)) ∈
      power V (S.card * (d+1) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S n ih =>
    let u (x) := ∏ i ∈ S, f i x
    let v (x) := ∏ i ∈ S, g i x
    have e : v ∈ power V (S.card * (d+1)) := by
      have t := product S g (fun _ => d+1) (fun i _ => b i)
      rwa [sum_const_nat (fun _ _ => rfl)] at t
    have i : (fun x => (f j x - g j x) * v x) ∈ power V (d + S.card * (d+1)) :=
      multiply (l j) e
    have k : (fun x => f j x * (u x - v x)) ∈ power V (d + S.card * (d+1)) := by
      by_cases z : S = ∅
      · simp [u,v,z,← Pi.zero_def]
      have r : 0 < S.card * (d+1) := Nat.mul_pos (card_pos.mpr (nonempty_iff_ne_empty.mpr z)) (by omega)
      exact power_mono (by omega : d+1+(S.card*(d+1)-1) ≤ _) (multiply (a j) ih)
    rw [card_insert_of_notMem n,add_mul,one_mul,show S.card * (d+1) + (d+1) - 1 =
      d + S.card * (d+1) by omega]
    convert (power V _).add_mem i k using 1
    ext x
    simp [u,v,prod_insert n]
    ring

def tritLabel (z : F) (x : F) := 1 - (x-z)*(x-z)

theorem tritLabel_degree {f : X → F} (a : f ∈ power V 2) (z : F) :
    (fun x => tritLabel z (f x)) ∈ power V 4 := by
  have b := (power V 2).sub_mem a (constant z)
  have m := multiply b b
  exact (power V 4).sub_mem (constant (V := V) (d := 4) 1) m

theorem tritLabel_diff {f : X → F} (a : f ∈ power V 2) (z : F) :
    (fun x => tritLabel z (f x)) - (fun x => tritLabel 0 (f x)) ∈ power V 3 := by
  have t := (power V 2).sub_mem ((power V 2).smul_mem (2*z) a) (constant (z*z))
  apply power_mono (by decide : 2 ≤ 3)
  convert t using 1
  ext x
  simp [tritLabel]
  ring

theorem label_product [Fintype J] [DecidableEq J] (z y : Vec J) :
    (∏ i, tritLabel (z i) (y i)) = if y = z then 1 else 0 := by
  by_cases e : y = z
  · simp [tritLabel,e]
  obtain ⟨i,n⟩ := Function.ne_iff.mp e
  have d : tritLabel (z i) (y i) = 0 := by
    rw [tritLabel,← pow_two,sign_square (sub_ne_zero.mpr n),sub_self]
  rw [prod_eq_zero (mem_univ i) d,ite_eq_right_of_eq_false _ _ (eq_false e)]

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
