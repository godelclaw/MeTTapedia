import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorScore

/-!
# Tests for a prescribed mass of the most popular labels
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


theorem popular [Fintype J] (G : Finset I) (f : I → J) (hs : s ≤ Fintype.card J) :
    ∃ D : Finset J, D.card = s ∧
      s*G.card ≤ Fintype.card J*(G.filter fun i => f i ∈ D).card := by
  let c := fun x => (G.filter fun i => f i = x).card
  obtain ⟨D,_,hd,hh⟩ := frequent univ c (by simpa using hs)
  have he : ∑ x, c x = G.card :=
    (card_eq_sum_card_fiberwise (f := f) fun _ _ => mem_univ _).symm
  have ht : ∑ x ∈ D, c x = (G.filter fun i => f i ∈ D).card := by
    have hh : ∀ i ∈ G.filter (fun i => f i ∈ D), f i ∈ D := fun _ h => (mem_filter.mp h).2
    rw [card_eq_sum_card_fiberwise hh]
    apply sum_congr rfl
    intro x hx
    unfold c
    congr 1
    ext i
    by_cases h : f i = x <;> simp [h,hx]
  rw [card_univ,he,ht] at hh
  exact ⟨D,hd,hh⟩

theorem popular_panel [Fintype J] (G : Finset I) (f : I → J)
    (hs : s ≤ Fintype.card J) (hk : 0 < k) (hd : Proper V G f) :
    ∃ H ⊆ G, s*G.card ≤ Fintype.card J * H.card ∧
      ∃ A, Partial V H k A ∧ (∀ T ∈ A, T ⊆ H) ∧ work A ≤ H.card ∧
        A.card*k ≤ G.card+(s+1)*k := by
  obtain ⟨D,hD,hf⟩ := popular G f hs
  let H := G.filter fun i => f i ∈ D
  let g : I → Option (↥D) := fun i => if h : f i ∈ D then some ⟨_,h⟩ else none
  have hg : Proper V H g := by
    intro i hi j hj hh he
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    simp only [g,dite_eq_left h₁,dite_eq_left h₂,Option.some.injEq,Subtype.mk.injEq] at he
    exact hd _ hi _ hj hh he
  obtain ⟨A,ha,hi,hw,hc⟩ := single g hk hg
  rw [Fintype.card_option,Fintype.card_coe,hD] at hc
  exact ⟨H,filter_subset ..,hf,A,ha,hi,hw,hc.trans
    (Nat.add_le_add (card_le_card (filter_subset ..)) (Nat.mul_le_mul_left _ (Nat.sub_le ..)))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
