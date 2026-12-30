import Mettapedia.Combinatorics.WitnessRigidity.WalkMixCycle

/-!
# The exact law of a Boolean sum reduced modulo a positive integer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p : ℕ} [NeZero p]

def residue (p : ℕ) {n : ℕ} (x : Bits (Fin n)) : ZMod p :=
  ∑ i, if x i then 1 else 0

def bin (n : ℕ) (i : ZMod p) :=
  univ.filter (fun x : Bits (Fin n) => residue p x = i)

def start (i : ZMod p) : ℚ := if i = 0 then 1 else 0

omit [NeZero p] in
theorem cons {n : ℕ} (b : Bool) (x : Bits (Fin n)) :
    residue p (Fin.cons (α := fun _ => Bool) b x) =
      (if b then 1 else 0) + residue p x := by
  simp only [residue,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

omit [NeZero p] in
theorem recurrence (n : ℕ) (i : ZMod p) :
    (bin (n+1) i).card = (bin n i).card + (bin n (i-1)).card := by
  simp only [bin,card_filter]
  let e : (Bool × Bits (Fin n)) ≃ Bits (Fin (n+1)) := Fin.consEquiv (fun _ => Bool)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  have he (x : Bits (Fin n)) : (1:ZMod p) + residue p x = i ↔ residue p x = i-1 := by
    rw [add_comm,eq_sub_iff_add_eq]
  simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,cons,Bool.false_eq_true,ite_false,ite_true,
    zero_add,he]

omit [NeZero p] in
theorem law (n : ℕ) (i : ZMod p) :
    (↑(bin n i).card : ℚ) = 2^n * (avg (prev p))^[n] start i := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = 0
    · simp [bin,residue,start,h,Bits]
    simp [bin,residue,start,h,Ne.symm h]
  | succ n ih =>
    rw [recurrence,Nat.cast_add,ih,ih,pow_succ,Function.iterate_succ_apply',avg]
    change _ = _ * ((_ + (avg (prev p))^[n] start (i-1))/2)
    ring

theorem energy_start (p : ℕ) [NeZero p] : energy (start (p := p)) = 1 := by
  simp [energy,start]

theorem sum_start (p : ℕ) [NeZero p] : (∑ i : ZMod p, smooth start i) = 1 := by
  rw [smooth,total]
  simp [start]

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
