import Mettapedia.Combinatorics.WitnessRigidity.LabelSlope

/-!
# A strict six-fifths condition for simultaneous coverage after deletion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {S : L → Finset Y} {V : Finset K}

theorem Affordable.reserve (h : Affordable F (Fintype.card L) J) (d : Y) :
    ∃ R : L → Finset Y, Representatives F J d R := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hc : J.card ≤ 2
    · exact h.pair hc d
    obtain ⟨j,hj,hb⟩ := h.split (by omega)
    let U := smallerColumns F J j
    have hu : U ⊆ J := filter_subset _ _
    have hh : U ⊂ J := ⟨hu,fun he => (lt_irrefl _) (mem_filter.mp (he hj)).2⟩
    obtain ⟨R,hr⟩ := ih U hh (h.sub hu)
    have hm : (J \ U).card + U.card = J.card :=
      (congrArg (· + U.card) (card_sdiff_of_subset hu)).trans (Nat.sub_add_cancel (card_le_card hu))
    have ht (i : K) (hi : i ∈ J \ U) :
        ((J \ U).card + 1) * Fintype.card L ≤
          2 * (((remove F (pool R)) i).erase d).card + 1 := by
      have hl : (F j).card ≤ (F i).card := le_of_not_gt fun hn =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hn⟩)
      change (J.card + U.card + 1) * Fintype.card L < _ at hb
      have he := left_after (pool R) F i d
      have hf := erase_budget d (F i)
      rw [← hm] at hb
      simp only [add_mul] at hb ⊢
      have := hr.card_pool
      omega
    obtain ⟨S,hs⟩ := half_size ht
    exact ⟨_,hr.attach hu hs⟩

theorem Affordable.complete [Fintype K] [Nonempty L]
    (h : Affordable F (Fintype.card L) (incident F d)) : ∃ f : Y → L, Complete f F d := by
  obtain ⟨R,hr⟩ := h.reserve d
  obtain ⟨f,hf⟩ := hr.extend
  exact ⟨f,fun j hj => hf j (mem_incident.mpr hj)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
