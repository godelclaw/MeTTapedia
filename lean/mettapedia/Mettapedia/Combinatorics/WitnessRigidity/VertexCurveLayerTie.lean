import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveLayer

/-!
# Dropping two coordinates identifies two words in the middle layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}


theorem enough_coordinates (hr : R ⊆ T) (ht : T.card = 2*l)
    (hi : Set.InjOn (· ∩ R) (T.powersetCard l : Set (Finset I))) :
    2*l ≤ R.card + 1 := by
  by_contra hn
  have hh : 1 < (T \ R).card := by rw [card_sdiff_of_subset hr]; omega
  obtain ⟨i,hi',j,hj',hne⟩ := one_lt_card.mp hh
  obtain ⟨hit,hni⟩ := mem_sdiff.mp hi'
  obtain ⟨hjt,hnj⟩ := mem_sdiff.mp hj'
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq
    (show l-1 ≤ ((T.erase i).erase j).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hjt⟩),card_erase_of_mem hit]
      omega)
  have he : W ⊆ T.erase i := hw.trans (erase_subset _ _)
  have hs : W ⊆ T := he.trans (erase_subset _ _)
  have h₁ : i ∉ W := fun h => notMem_erase i _ (he h)
  have h₂ : j ∉ W := fun h => notMem_erase j _ (hw h)
  have ha : insert i W = insert j W := by
    refine hi (mem_powersetCard.mpr ⟨insert_subset hit hs,?_⟩)
      (mem_powersetCard.mpr ⟨insert_subset hjt hs,?_⟩) ?_
    · rw [card_insert_of_notMem h₁]; omega
    · rw [card_insert_of_notMem h₂]; omega
    ext k
    simp only [mem_insert,mem_inter]
    grind
  exact h₁ ((mem_insert.mp (ha ▸ mem_insert_self i W : i ∈ insert j W)).resolve_left hne)

theorem sparse_tie (hr : R ⊆ S) (hl : 2*l ≤ S.card)
    (hh : 2^R.card + (2*l).choose l ≤ 2 * binomialSum R.card (l+1)) :
    2*l ≤ R.card + 1 ∧ R.card ≤ 2*l := by
  have hu : R.card ≤ 2*l := by
    by_contra! h
    have := sparse_large h
    have := Nat.choose_pos (show l ≤ 2*l by omega)
    omega
  obtain ⟨T,ht,_,hc⟩ := exists_subsuperset_card_eq hr hu hl
  refine ⟨enough_coordinates ht hc (card_image_iff.mp
    (le_antisymm card_image_le ?_)),hu⟩
  rw [card_powersetCard,hc]
  exact le_trans (Nat.le_of_add_le_add_left (hh.trans (two_balls _ _)))
    (card_le_card (projection_layer ht hc))

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
