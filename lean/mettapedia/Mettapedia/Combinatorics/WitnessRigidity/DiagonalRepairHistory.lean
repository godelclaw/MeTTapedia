import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairDeadline
import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairSchedule

/-!
# Exact budget and deadline for every replication factor
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
variable {u : ℝ} {p q : World n → ℝ} {m : ℕ}
variable {k B h i j : ℕ}

theorem run_iff (hn : 0 < n) (hk : 0 < k) :
    Run n k B h ↔ k ≤ h * (B / (2 * denom n)) := by
  refine ⟨deadline hn,?_⟩
  intro hh
  let c := B / (2*denom n)
  let u := fun i : ℕ => min k (i*c)
  refine ⟨fun i => segment n (position n k (u i)),?_,?_,?_,?_⟩
  · simp [u,position]
  · have he : u h = k := min_eq_left hh
    dsimp only
    rw [he,end_eq n hk]
  · exact fun i _ => available n hk (min_le_left _ _)
  intro i _
  apply affordable hk
  · apply min_le_min le_rfl
    exact Nat.mul_le_mul_right _ (Nat.le_succ i)
  change min k ((i+1)*c) - min k (i*c) ≤ c
  rw [Nat.succ_mul]
  apply Nat.sub_le_iff_le_add.mpr
  rw [add_comm c]
  rcases le_total k (i*c) with h | h
  · rw [min_eq_left h]
    exact le_trans (min_le_left _ _) (Nat.le_add_right ..)
  · rw [min_eq_right h]
    exact min_le_right _ _

theorem possible (hn : 0 < n) (hk : 0 < k) :
    (∃ h, Run n k B h) ↔ 2 * denom n ≤ B := by
  constructor
  · rintro ⟨h,hh⟩
    by_contra! hlt
    rw [run_iff hn hk,Nat.div_eq_of_lt hlt,mul_zero] at hh
    exact hk.not_ge hh
  intro hB
  refine ⟨k,(run_iff hn hk).mpr ?_⟩
  have hc : 1 ≤ B / (2*denom n) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (denom_pos n))).mpr
      (by simpa using hB)
  simpa only [mul_one] using Nat.mul_le_mul_left k hc

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
