import Mettapedia.Combinatorics.WitnessRigidity.FrameCountProfile

/-!
# An upper bound for the relative increase under independent sampling
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

noncomputable section

variable {n k : ℕ} {q : ℚ}

theorem profile_pos (a : 1 < q) (b : k ≤ n) : 0 < profile q n k := by
  induction k generalizing n with
  | zero => simp [profile]
  | succ k ih =>
    rw [profile]
    exact add_pos (ih (n := n) (by omega))
      (div_pos (ih (by omega)) (sub_pos.mpr (one_lt_pow₀ a (by omega))))

theorem profile_mono (a : 1 < q) (b : k ≤ n) : profile q n k ≤ profile q n n := by
  suffices h : ∀ i ≥ k, i ≤ n → profile q n k ≤ profile q n i from h n b le_rfl
  intro i e
  induction e with
  | refl => exact fun _ => le_rfl
  | @step i _ ih =>
    intro d
    rw [profile]
    apply (ih (by omega)).trans
    apply le_add_of_nonneg_right
    exact (div_pos (profile_pos a (by omega)) (sub_pos.mpr (one_lt_pow₀ a (by omega)))).le

theorem profile_le (a : 1 < q) (b : k ≤ n+1) :
    profile q (n+1) k ≤ 1 + k * (profile q n n / (q^(n+1)-1)) := by
  induction k with
  | zero => simp [profile]
  | succ k ih =>
    rw [profile,Nat.succ_sub_one,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add (ih (by omega))
      (div_le_div_of_nonneg_right (profile_mono a (by omega))
        (sub_pos.mpr (one_lt_pow₀ a (Nat.succ_ne_zero n))).le)

theorem exponential (a : 5 ≤ n) : ((n:ℚ)+2)^2 ≤ 2 * 2^n := by
  induction a with
  | refl => norm_num
  | @step i b ih =>
    have e : (5:ℚ) ≤ i := by exact_mod_cast b
    rw [pow_succ (2:ℚ) i,Nat.cast_succ]
    nlinarith

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
