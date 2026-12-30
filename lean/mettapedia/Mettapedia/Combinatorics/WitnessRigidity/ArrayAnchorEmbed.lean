import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorPlace

/-!
# Embedding finite test systems without increasing their incidence count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}

variable {G H : Finset I} {z : I → ℕ}

variable {U₁ U₂ : Finset J} {F F' : J → Finset I} {ok : I → J → Prop}


theorem place [Fintype J] (ha : Partial V G k A) (hi : ∀ T ∈ A, T ⊆ G)
    (hc : A.card ≤ U₁.card) (ho : ∀ i ∈ G, ∀ x ∈ U₁, ok i x) :
    ∃ F, Placed V G k ok U₁ F ∧ load F = work A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥A) ≤ Fintype.card (↥U₁) by simpa)
  let f : ↥A → J := fun T => (e T).val
  have hf : Function.Injective f := fun T U ht => e.injective (Subtype.ext ht)
  let F : J → Finset I := Function.extend f Subtype.val (fun _ => ∅)
  have he (T : ↥A) : F (f T) = T.val := hf.extend_apply _ _ T
  have hz (x) (hx : ¬∃ T, f T = x) : F x = ∅ := Function.extend_apply' _ _ _ hx
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro x i h
    by_cases hh : ∃ T, f T = x
    · obtain ⟨T,rfl⟩ := hh
      rw [he] at h
      have hh := hi _ T.property h
      exact ⟨hh,ho i hh _ (e T).property,(e T).property⟩
    simp [hz x hh] at h
  · intro x
    by_cases hh : ∃ T, f T = x
    · obtain ⟨T,rfl⟩ := hh
      rw [he]
      exact ha.small _ T.property
    simp [hz x hh]
  · intro i h j hd
    obtain ⟨T,ht,hT⟩ := ha.repairs i h j hd
    exact ⟨f ⟨T,ht⟩,by rw [he]; exact hT⟩
  unfold load
  rw [← sum_subset (subset_univ (A.attach.image f)) (by
    intro x _ hx
    have hh : ¬∃ T, f T = x := by
      rintro ⟨T,rfl⟩
      exact hx (mem_image_of_mem _ (mem_attach _ T))
    simp [hz _ hh]),sum_image hf.injOn]
  simp_rw [he]
  exact sum_attach A card

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
