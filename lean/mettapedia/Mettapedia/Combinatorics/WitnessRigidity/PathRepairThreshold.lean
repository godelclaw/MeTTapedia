import Mettapedia.Combinatorics.WitnessRigidity.PathRepairSufficiency

/-!
# The smallest single revision budget
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}
variable {p : ℕ → DiagonalRepair.State n}


theorem ticks_pos (n : ℕ) (hk : 0 < k) : 0 < ticks n k :=
  Nat.mul_pos hk (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega)))

theorem Revision.edit (hp : Revision k h p) (hk : 0 < k) :
    ∃ i < h, 6 ≤ cost (entries n*k) (p i) (p (i+1)) := by
  by_contra! hh
  have he (i) (hi : i < h) : distance₁ n (record k p i) (record k p (i+1)) = 0 := by
    have hu := (cost_bound (hp.valid i hi.le).readout
      (hp.valid (i+1) hi).readout).trans_lt (hh i hi)
    have ht : (distance₁ n (record k p i) (record k p (i+1)):ℝ) < 1 := by
      unfold record
      linarith
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast ht))
  have hz (i) (hi : i ≤ h) : record k p i 0 = 0 := by
    induction i with
    | zero => exact hp.beginning hk _ (Nat.zero_le _)
    | succ i ih =>
      have hw := he i hi
      rw [distance₁,Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)] at hw
      have hh' := hw 0 (mem_univ _)
      change (record k p (i+1) 0 - record k p i 0).natAbs = 0 at hh'
      rw [ih (by omega)] at hh'
      omega
  have hf := hz h le_rfl
  rw [hp.endpoints hk 0 (Nat.zero_le _)] at hf
  simp [full,finish,hk.ne'] at hf

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
