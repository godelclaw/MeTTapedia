import Mettapedia.Combinatorics.WitnessRigidity.LabelHarmonic

/-!
# A suffix always meets the half-size condition after the cheaper prefix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {S : L → Finset Y} {V : Finset K}

theorem Affordable.split (h : Affordable F q J) (hc : 3 ≤ J.card) :
    ∃ j ∈ J, (J.card + (smallerColumns F J j).card + 1) * q < 2 * (F j).card := by
  by_contra! hh
  have he := sum_le_sum (s := J) (fun i hi => hh i hi)
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at he
  have ht := h.harmonic (card_pos.mp (by omega))
  have hr := Nat.mul_le_mul_right q (ranks F J)
  have hn := Nat.mul_le_mul_right (J.card*q) hc
  nlinarith only [he,ht,hr,hn]

theorem erase_budget (d : Y) (S : Finset Y) : S.card ≤ (S.erase d).card + 1 := by
  by_cases h : d ∈ S
  · rw [card_erase_add_one h]
  rw [erase_eq_of_notMem h]
  omega

theorem Affordable.pair (h : Affordable F (Fintype.card L) J) (hc : J.card ≤ 2) (d : Y) :
    ∃ R : L → Finset Y, Representatives F J d R := by
  by_cases he : ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧
      Fintype.card L ≤ ((F i).erase d ∩ (F j).erase d).card
  · obtain ⟨i,hi,j,hj,hne,hb⟩ := he
    have hu : ({i,j} : Finset K) ⊆ J := insert_subset hi (singleton_subset_iff.mpr hj)
    have hm : ({i,j} : Finset K) = J := eq_of_subset_of_card_le hu
      (by rw [card_pair hne];exact hc)
    have hh (k : K) (hk : k ∈ J) :
        (F i).erase d ∩ (F j).erase d ⊆ (F k).erase d := by
      rw [← hm] at hk
      rcases mem_insert.mp hk with rfl|hs
      · exact inter_subset_left
      rw [mem_singleton.mp hs]
      exact inter_subset_right
    obtain ⟨R,hr,_⟩ := shared hb ⟨i,hi⟩ hh
    exact ⟨R,hr⟩
  push Not at he
  apply Suitable.representatives
  apply sufficient
  · intro j hj
    exact Nat.le_of_lt_succ ((h.large j hj).trans_le (erase_budget d (F j)))
  intro i hi j hj hne
  have hu : ({i,j} : Finset K) ⊆ J := insert_subset hi (singleton_subset_iff.mpr hj)
  have hh := (h.sub hu).harmonic ⟨i,mem_insert_self _ _⟩
  rw [card_pair hne,sum_pair hne] at hh
  have hl := he i hi j hj hne
  have hm := Nat.mul_le_mul_right (Fintype.card L) hc
  have ht := card_union_add_card_inter ((F i).erase d) ((F j).erase d)
  have h₁ := erase_budget d (F i)
  have h₂ := erase_budget d (F j)
  norm_num at hh
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
