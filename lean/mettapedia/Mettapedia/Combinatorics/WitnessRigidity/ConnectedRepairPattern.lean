import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairCharacterization
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

/-!
# A distinct isolated vector for each choice of internal positions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
variable {s t : Finset ℕ}


def pattern (s : Finset ℕ) : Clock
  | 0 => 0
  | i+1 => 2 * pattern s i + if i ∈ s then 1 else 0

def choices (n r : ℕ) := (Ico 1 (n-1)).powersetCard r

theorem count (n r : ℕ) : (choices n r).card = (n-2).choose r := by
  rw [choices,card_powersetCard,Nat.card_Ico]
  rfl

theorem signal (s : Finset ℕ) (i : ℕ) :
    drift (pattern s) i = if i ∈ s then 1 else 0 := by
  rw [drift,pattern,add_sub_cancel_left]

theorem range_bound (s : Finset ℕ) (i : ℕ) :
    0 ≤ pattern s i ∧ pattern s i < 2^i := by
  induction i with
  | zero => simp [pattern]
  | succ i ih =>
    rw [pattern,pow_succ]
    split <;> omega

theorem capacity (s : Finset ℕ) (hk : 0 < k) : Inside n k (pattern s) := by
  intro i _
  have hh : 2^i ≤ full k i := by
    rw [full,finish]
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega)
      (show (0:ℤ) ≤ 2^i by positivity)
  exact ⟨(range_bound _ _).1,(range_bound _ _).2.le.trans hh⟩

theorem subset (hs : s ∈ choices n r) : s ⊆ range n := by
  intro i hi
  have hh := mem_Ico.mp ((mem_powersetCard.mp hs).1 hi)
  exact mem_range.mpr (by omega)

theorem fee (hs : s ∈ choices n r) : bill n (pattern s) = r := by
  have hh : (range n).filter (· ∈ s) = s := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨subset hs h,h⟩⟩
  have he (i : ℕ) : (drift (pattern s) i).natAbs = if i ∈ s then 1 else 0 := by
    rw [signal]
    split <;> decide
  simp only [bill,he,← sum_filter,hh,sum_const,smul_eq_mul,mul_one,(mem_powersetCard.mp hs).2]

theorem pinned (hn : 2 ≤ n) (hs : s ∈ choices n r) : Pinned n r (pattern s) := by
  have he := (mem_powersetCard.mp hs).1
  have hl : 0 ∉ s := fun h => by have := mem_Ico.mp (he h); omega
  have hr : n-1 ∉ s := fun h => (mem_Ico.mp (he h)).2.false
  rw [isolated hn]
  refine ⟨fee hs,by simp [signal,hl],by simp [signal,hr],?_,?_⟩
  · intro i _
    rw [signal]
    split <;> decide
  intro i _
  rw [signal,signal]
  split_ifs <;> simp


theorem different (hn : 2 ≤ n) (hs : s ∈ choices n r) (ht : t ∈ choices n r)
    (hh : Path n r (pattern s) (pattern t)) : s = t := by
  have he := (pinned hn hs).fixed hh
  ext i
  by_cases hi : i < n
  · have hd : drift (pattern s) i = drift (pattern t) i := by
      rw [drift,drift,he i hi.le,he (i+1) hi]
    rw [signal,signal] at hd
    split_ifs at hd <;> simp_all
  exact iff_of_false (fun h => hi (mem_range.mp (subset hs h)))
    (fun h => hi (mem_range.mp (subset ht h)))

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
