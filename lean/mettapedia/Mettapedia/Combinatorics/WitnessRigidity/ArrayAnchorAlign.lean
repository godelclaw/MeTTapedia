import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorMerge

/-!
# Repair by small local panels with bounded interaction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}


theorem mask_count (r l : ℕ) : Fintype.card (Mask r l) = l^r := by
  simp [Mask]

theorem Compatible.align [NeZero l] [Fintype J] {W : Finset J → ℕ}
    (h : Compatible P τ V G Z F)
    (hp : ∀ X ∈ P, X.Nonempty)
    (hc : ∀ X ∈ P, ∀ y i, (F X y i).card ≤ k)
    (hf : ∀ X ∈ P, ∑ y, ∑ i, (F X y i).card ≤ W X)
    (hw : ∀ i, ∑ Y ∈ P, (if i ∈ Y then W Y else 0) ≤ u)
    (hs : ∀ X ∈ P, X.card ≤ b) (hn : ∑ X ∈ P, W X ≤ n)
    (ha : (l^r)^3*n*(b*u) ≤ a^2)
    (ht : (∑ X ∈ P, ∑ y, ∑ i, (F X y i).card)+a+l^r*(t*k)
      ≤ l^r*(t*w)) :
    ∃ A, Partial V G w A ∧ A.card ≤ l^r*t := by
  simp only [← mask_count r l] at ha ht
  obtain ⟨σ,π,hπ⟩ := aligned (route_local τ hp) hc hf hw hs hn ha ht
  refine ⟨univ.image (merged P τ F σ π),⟨?_,?_⟩,card_image_le.trans_eq ?_⟩
  · intro T ht
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht
    exact hπ p.1 p.2
  · intro i hi j hd
    obtain ⟨p,hp⟩ := h.merge σ π hi hd
    exact ⟨_,mem_image_of_mem _ (mem_univ p),hp⟩
  rw [card_univ,Fintype.card_prod,mask_count,Fintype.card_fin]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
