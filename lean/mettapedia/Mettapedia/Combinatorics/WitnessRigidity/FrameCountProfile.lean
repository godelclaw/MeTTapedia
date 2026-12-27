import Mettapedia.Combinatorics.WitnessRigidity.FrameCountSharp

/-!
# The relative maximum obeys a two-term recurrence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

noncomputable section

variable {n k : ℕ} {q : ℚ}

/-- Number of ordered k-frames in dimension n. -/
def frames (q : ℚ) (n k : ℕ) : ℚ := ∏ i ∈ range k, (q^n - q^i)

/-- Ratio between the maximal hit probability on an independent tuple
and the hit probability for independent sampling with replacement. -/
def profile (q : ℚ) (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => profile q n k + profile q (n-1) k / (q^n-1)

theorem frames_pos (a : 1 < q) (b : k ≤ n) : 0 < frames q n k := by
  apply prod_pos
  exact fun i hi => sub_pos.mpr (pow_lt_pow_right₀ a (lt_of_lt_of_le (mem_range.mp hi) b))

theorem first (q : ℚ) (n k : ℕ) :
    frames q (n+1) (k+1) = (q^(n+1)-1) * q^k * frames q n k := by
  unfold frames
  rw [prod_range_succ',pow_zero]
  have e (i : ℕ) : q^(n+1) - q^(i+1) = q * (q^n - q^i) := by
    rw [pow_succ,pow_succ]
    ring
  simp_rw [e,prod_mul_distrib,prod_const,card_range]
  ring

theorem normalize (a : 1 < q) (room : k ≤ n) :
    peak q n k = ((q-1)/q)^k * frames q n k * profile q n k := by
  induction k generalizing n with
  | zero => simp [peak,frames,profile]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have d : q^(n+1)-1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ a (Nat.succ_ne_zero n))).ne'
      rw [peak,profile,ih (n := n+1) (by omega),Nat.succ_sub_one,ih (n := n) (by omega),
        pow_succ _ k,mul_add _ (profile q (n+1) k),mul_assoc _ _ (profile q n k / _)]
      have e : frames q (n+1) (k+1) * (profile q n k / (q^(n+1)-1)) =
          q^k * frames q n k * profile q n k := by
        rw [first]
        field_simp
      rw [e,show frames q (n+1) (k+1) =
            frames q (n+1) k * (q^(n+1)-q^k) from prod_range_succ _ _]
      ring

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
