import Mettapedia.Combinatorics.WitnessRigidity.BoundedArithmetic

/-!
# Summing exact powers over all subset sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}


theorem Enough.total {b N : ℕ} (h : Enough M B a d) (hb : 0 < B)
    (hp : 0 < s) (hs : s ≤ a) (hf : b^2 * B^s ≤ N^2 * (2*s)^s) :
    2^s * (M.choose s * b^(d+2)) ≤ N^(d+2) := by
  have he : 2^s * (M.choose s * s^s) ≤ (8*M)^s := by
    refine (Nat.mul_le_mul_left _ (binomial M s)).trans_eq ?_
    rw [← mul_pow,← mul_assoc]
    rfl
  have hr : ((8*M)^s)^2 * ((2*s)^s)^(d+2) ≤ (s^s)^2 * (B^s)^(d+2) := by
    have hh := Nat.pow_le_pow_left (h.each hs) s
    simp only [mul_pow,← pow_mul] at hh ⊢
    rw [mul_comm s 2,mul_comm s (d+2)]
    exact hh
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (s^s)^2 * (B^s)^(d+2) by positivity)
  calc
    _ = (2^s * (M.choose s * s^s))^2 * (b^2 * B^s)^(d+2) := by
      simp only [mul_pow,← pow_mul]; ring
    _ ≤ ((8*M)^s)^2 * (N^2 * (2*s)^s)^(d+2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left he _) (Nat.pow_le_pow_left hf _)
    _ = (N^(d+2))^2 * (((8*M)^s)^2 * ((2*s)^s)^(d+2)) := by
      rw [mul_pow (N^2),← pow_mul N,← pow_mul N,mul_comm 2 (d+2)]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ hr

theorem dyadic (a : ℕ) (f : ℕ → ℕ) (N : ℕ) (hn : 0 < N)
    (h : ∀ i < a, 2^(i+1) * f i ≤ N) : (∑ i ∈ range a, f i) < N := by
  induction a generalizing f with
  | zero => simpa
  | succ a ih =>
    have ht := ih (fun i => 2 * f (i+1)) (by
      intro i hi
      rw [← mul_assoc,← pow_succ]
      exact h (i+1) (by omega))
    rw [← mul_sum] at ht
    have hz : 2 * f 0 ≤ N := h 0 (by omega)
    rw [sum_range_succ']
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
