import Mettapedia.Combinatorics.WitnessRigidity.AddressMixSplice

/-!
# Smoothing by a fair choice between staying and applying a permutation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {L : Type} [Fintype L] {σ : Equiv.Perm L} {f : L → ℚ}

def energy (f : L → ℚ) := ∑ i, f i ^ 2

def diff (σ : Equiv.Perm L) (f : L → ℚ) (i : L) := f i - f (σ i)

def avg (σ : Equiv.Perm L) (f : L → ℚ) (i : L) := (f i + f (σ i)) / 2

theorem positive (f : L → ℚ) : 0 ≤ energy f :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem identity (σ : Equiv.Perm L) (f : L → ℚ) :
    4 * energy (avg σ f) + energy (diff σ f) = 4 * energy f := by
  have hh : 4 * energy f = 2 * energy f + 2 * ∑ i, f (σ i) ^ 2 := by
    have := Equiv.sum_comp σ (fun i => f i ^ 2)
    unfold energy
    rw [this]
    ring
  rw [hh]
  unfold energy
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold avg diff;ring

theorem dec (σ : Equiv.Perm L) (f : L → ℚ) : energy (avg σ f) ≤ energy f := by
  linarith [identity σ f,positive (diff σ f)]

theorem dec_diff (σ : Equiv.Perm L) (f : L → ℚ) :
    energy (diff σ (avg σ f)) ≤ energy (diff σ f) := by
  have he : diff σ (avg σ f) = avg σ (diff σ f) := by
    funext i
    unfold diff avg
    ring
  rw [he]
  exact dec ..

theorem decrease (σ : Equiv.Perm L) (f : L → ℚ) (n : ℕ) :
    n * energy (diff σ ((avg σ)^[n] f)) + 4 * energy ((avg σ)^[n] f) ≤ 4 * energy f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
    have hd := mul_le_mul_of_nonneg_left (dec_diff σ ((avg σ)^[n] f)) (Nat.cast_nonneg (α := ℚ) n)
    linarith [identity σ ((avg σ)^[n] f),dec_diff σ ((avg σ)^[n] f)]

theorem local_bound (σ : Equiv.Perm L) (f : L → ℚ) (n : ℕ) (i : L) :
    n * (diff σ ((avg σ)^[n] f) i)^2 ≤ 4 * energy f := by
  apply le_trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun j =>
    (diff σ ((avg σ)^[n] f) j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) (Nat.cast_nonneg n))
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (positive _))).trans (decrease σ f n)

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
