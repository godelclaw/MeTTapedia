import Mettapedia.Combinatorics.WitnessRigidity.LabelSuitable

/-!
# A half-size condition via common representatives for overlapping pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {S : L → Finset Y} {V : Finset K}

theorem left_after (Z : Finset Y) (F : K → Finset Y) (i : K) (d : Y) :
    ((F i).erase d).card ≤ ((remove F Z i).erase d).card + Z.card := by
  have he : (F i).erase d ⊆ (remove F Z i).erase d ∪ Z := by
    intro x hx
    by_cases h : x ∈ Z
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_erase.mpr
      ⟨(mem_erase.mp hx).1,mem_sdiff.mpr ⟨(mem_erase.mp hx).2,h⟩⟩)
  exact (card_le_card he).trans (card_union_le _ _)

theorem half_size
    (h : ∀ i ∈ J, (J.card + 1) * Fintype.card L ≤ 2 * ((F i).erase d).card + 1) :
    ∃ R : L → Finset Y, Representatives F J d R := by
  induction J using Finset.strongInductionOn generalizing F with
  | _ J ih =>
    by_cases he : ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧
        Fintype.card L ≤ ((F i).erase d ∩ (F j).erase d).card
    · obtain ⟨i,hi,j,hj,hne,hb⟩ := he
      let U : Finset K := {i,j}
      have hu : U ⊆ J := insert_subset hi (singleton_subset_iff.mpr hj)
      have hc : U.card = 2 := card_pair hne
      have hh (k : K) (hk : k ∈ U) :
          (F i).erase d ∩ (F j).erase d ⊆ (F k).erase d := by
        rcases mem_insert.mp hk with rfl|hs
        · exact inter_subset_left
        rw [mem_singleton.mp hs]
        exact inter_subset_right
      obtain ⟨R,hr,hz⟩ := shared hb (show U.Nonempty from ⟨i,mem_insert_self _ _⟩) hh
      have hss : J \ U ⊂ J := ⟨sdiff_subset,
        fun h => (mem_sdiff.mp (h hi)).2 (mem_insert_self _ _)⟩
      have hm : J.card = (J \ U).card + 2 := by
        have := card_le_card hu
        rw [card_sdiff_of_subset hu];omega
      have hg (k : K) (hk : k ∈ J \ U) := h k (mem_sdiff.mp hk).1
      have hs (k : K) (hk : k ∈ J \ U) :
          ((J \ U).card + 1) * Fintype.card L ≤
            2 * (((remove F (pool R)) k).erase d).card + 1 := by
        have hb := hg k hk
        have hw := left_after (pool R) F k d
        nlinarith only [hb,hw,hz,congrArg (fun z => z * Fintype.card L) hm]
      obtain ⟨S,hs⟩ := ih _ hss hs
      exact ⟨_,hr.attach hu hs⟩
    push Not at he
    apply Suitable.representatives
    apply sufficient
    · intro i hi
      have hh : 2 * Fintype.card L ≤ (J.card + 1) * Fintype.card L :=
        Nat.mul_le_mul_right _ (by have := card_pos.mpr (show J.Nonempty from ⟨i,hi⟩);omega)
      have := h i hi
      omega
    intro i hi j hj hne
    have hh := he i hi j hj hne
    have hu := card_union_add_card_inter ((F i).erase d) ((F j).erase d)
    have h₁ := h i hi
    have h₂ := h j hj
    rw [add_mul,one_mul] at h₁ h₂
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
