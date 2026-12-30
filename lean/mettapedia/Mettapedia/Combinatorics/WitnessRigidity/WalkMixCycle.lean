import Mettapedia.Combinatorics.WitnessRigidity.WalkMixEnergy

/-!
# A rational pointwise mixing bound on a finite cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p : ℕ} [NeZero p]

def steps (p : ℕ) := 4 * p^8

def prev (p : ℕ) : Equiv.Perm (ZMod p) where
  toFun i := i-1
  invFun i := i+1
  left_inv _ := by simp
  right_inv _ := by simp

def smooth (f : ZMod p → ℚ) := (avg (prev p))^[steps p] f

theorem next_bound (f : ZMod p → ℚ) (hf : energy f ≤ 1) (i : ZMod p) :
    smooth f i - smooth f (i-1) ≤ 1 / (p:ℚ)^4 := by
  have hh := (local_bound (prev p) f (steps p) i).trans (mul_le_mul_of_nonneg_left hf
    (by norm_num : (0:ℚ) ≤ 4))
  change (↑(4 * p^8 : ℕ) : ℚ) * (smooth f i - smooth f (i-1))^2 ≤ 4 * 1 at hh
  push_cast at hh
  have hp : (0:ℚ) < p := by exact_mod_cast (NeZero.pos p)
  rw [le_div_iff₀ (by positivity)]
  have he : ((smooth f i - smooth f (i-1)) * (p:ℚ)^4)^2 ≤ 1 := by
    rw [mul_pow,← pow_mul,show 4*2 = (8:ℕ) by decide]
    linarith
  nlinarith

theorem walk (f : ZMod p → ℚ) (hf : energy f ≤ 1) (i : ZMod p) (n : ℕ) :
    smooth f i - smooth f (i-n) ≤ (n:ℚ) * (1 / (p:ℚ)^4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← sub_sub,Nat.cast_succ,add_mul,one_mul]
    linarith [next_bound f hf (i-n)]

theorem spread (f : ZMod p → ℚ) (hf : energy f ≤ 1) (i j : ZMod p) :
    smooth f i - smooth f j ≤ (p:ℚ) * (1 / (p:ℚ)^4) := by
  have hh := walk f hf i (i-j).val
  rw [ZMod.natCast_zmod_val,sub_sub_cancel] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (i-j).val_lt.le) (by positivity))

theorem total {L : Type} (σ : Equiv.Perm L) [Fintype L] (f : L → ℚ) (n : ℕ) :
    (∑ i, (avg σ)^[n] f i) = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [avg,div_eq_mul_inv,← sum_mul,sum_add_distrib,Equiv.sum_comp,ih]
    ring

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
