import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPure

/-!
# Indexing a finite family by an arbitrary larger test budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


theorem pad (ha : Partial V G k A) (hi : ∀ T ∈ A, T ⊆ G) (hr : A.card ≤ r) :
    ∃ F : Fin r → Finset I, Panel G V k F ∧ (∑ c, (F c).card) = work A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥A) ≤ Fintype.card (Fin r) by simpa)
  let F : Fin r → Finset I := Function.extend e Subtype.val (fun _ => ∅)
  have he (T : ↥A) : F (e T) = T.val := e.injective.extend_apply _ _ T
  have hz (c) (hc : ¬∃ T, e T = c) : F c = ∅ := Function.extend_apply' _ _ _ hc
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro c
    by_cases h : ∃ T, e T = c
    · obtain ⟨T,rfl⟩ := h
      rw [he]
      exact hi _ T.property
    rw [hz c h]
    exact empty_subset _
  · intro c
    by_cases h : ∃ T, e T = c
    · obtain ⟨T,rfl⟩ := h
      rw [he]
      exact ha.small _ T.property
    simp [hz c h]
  · intro i h j hd
    obtain ⟨T,ht,hT⟩ := ha.repairs i h j hd
    exact ⟨e ⟨T,ht⟩,by rw [he]; exact hT⟩
  rw [← sum_subset (subset_univ (A.attach.image e)) (by
    intro c _ hc
    have hh : ¬∃ T, e T = c := by
      rintro ⟨T,rfl⟩
      exact hc (mem_image_of_mem _ (mem_attach _ T))
    simp [hz _ hh]),sum_image e.injective.injOn]
  simp_rw [he]
  exact sum_attach A card

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
