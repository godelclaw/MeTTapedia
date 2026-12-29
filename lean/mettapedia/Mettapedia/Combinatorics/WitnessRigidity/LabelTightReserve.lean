import Mettapedia.Combinatorics.WitnessRigidity.LabelTightTier

/-!
# An edited labeling at unit charge with short exception lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

theorem Tight.reserve (h : Tight F (Fintype.card L) J) (hq : 0 < Fintype.card L) (d : Y) :
    ∃ R : L → Finset Y, Representatives F J d R := by
  obtain ⟨R,hr⟩ := h.distinct.representatives (d := d) Function.injective_id hq
  exact ⟨R,fun a => (hr.size a).trans card_image_le,hr.separate,
    fun j hj => hr.meets _ (mem_image_of_mem F hj)⟩

theorem Tight.reduce (h : Tight F (Fintype.card L) J)
    (hd : ∀ j ∈ J, d ∈ F j) (hq : 0 < Fintype.card L) :
    ∃ (U : Finset K) (R : L → Finset Y), Reduction F J U d R ∧
      Light F (Fintype.card L) (J \ U) := by
  rcases J.eq_empty_or_nonempty with h0|⟨j,hj⟩
  · have hl : Light F (Fintype.card L) J := by simp [Light,h0]
    obtain ⟨U,R,hr⟩ := hl.reduce hd hq
    exact ⟨U,R,hr,hl.sub sdiff_subset⟩
  obtain ⟨n,hlo,hhi,hcut⟩ := h.cutoff (by decide : 24 < 32768)
  let U := insert j (below F J (n * Fintype.card L))
  have hu : U ⊆ J := insert_subset hj (filter_subset _ _)
  have he := card_insert_le j (below F J (n * Fintype.card L))
  have hc : 2 * U.card < n := by unfold U;omega
  obtain ⟨R,hr⟩ := (h.sub hu).reserve hq d
  have hs (i : K) (hi : i ∈ J \ U) : n * Fintype.card L < (F i).card := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge (fun hl => hn (mem_insert_of_mem (mem_filter.mpr ⟨hm,hl⟩)))
  have hh (i : K) (hi : i ∈ J \ U) := hr.rest_size hc hq (hs i hi)
  have ht : J \ U ⊂ J := ⟨sdiff_subset,
    fun h => (mem_sdiff.mp (h hj)).2 (mem_insert_self _ _)⟩
  refine ⟨U,R,⟨hr,by omega,?_,hh⟩,h.strict hq ht⟩
  intro i hi
  have hu := hh i hi
  have hb := (Nat.mul_le_mul_right _ hlo).trans_lt (hs i hi)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
