import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvicePivot
import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceMenu

/-!
# Closed form for the advice capacity at any nonempty block size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {s t : Finset I} {i j : I} {δ : ℝ} {p : Response I}

def bias (k : ℕ) : ℝ :=
  ((k-1).choose ((k-1)/2) : ℝ) / 2^(k-1)

theorem score_eq (hi : i ∈ s) : score (maj s) i = threshold I (bias s.card) := by
  let t := s.erase i
  have ht : i ∉ t := notMem_erase i s
  have hh : t.card = s.card - 1 := card_erase_of_mem hi
  have hh' : score (maj s) i =
      (t.card.choose (t.card/2) : ℝ) * 2^(Fintype.card I - t.card) := by
    simpa only [show insert i t = s from insert_erase hi] using correlation ht
  rw [hh',threshold,bias,← hh,← mul_div_assoc]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (card_le_univ t),mul_comm]

theorem score_test (hs : s.Nonempty) : s.card ≤ capacity I δ ↔ δ ≤ bias s.card := by
  rw [fits]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hs
    have hh := h i hi
    rw [score_eq hi,threshold,threshold] at hh
    exact le_of_mul_le_mul_left hh (by positivity)
  intro h i hi
  rw [score_eq hi,threshold,threshold]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem formula {k : ℕ} (hk : 0 < k) : k ≤ capacity I δ ↔
    k ≤ Fintype.card I ∧ δ ≤ bias k := by
  have hh : capacity I δ ≤ Fintype.card I := by
    obtain ⟨s,_,he⟩ := attained I δ
    exact he.trans_le (card_le_univ s)
  by_cases h : k ≤ Fintype.card I
  · obtain ⟨s,_,he⟩ := exists_subset_card_eq (show k ≤ (univ : Finset I).card by simpa)
    rw [and_iff_right h,← he,score_test (card_pos.mp (he.trans_gt hk))]
  exact iff_of_false (fun he => h (he.trans hh)) (fun he => h he.1)

theorem exact_threshold (h : 1/2 < δ) (h' : δ ≤ 1) [Nonempty I] :
    capacity I δ = 1 := by
  have hh : ¬ 2 ≤ capacity I δ := by
    intro ht
    have hb := ((formula (by decide : 0 < 2)).mp ht).2
    exact h.not_ge (by simpa [bias] using hb)
  have := one h' (Classical.arbitrary I)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
