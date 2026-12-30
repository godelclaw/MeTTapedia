import Mettapedia.Combinatorics.WitnessRigidity.TriggerRimBasis

/-!
# Packing dependent fixed sets into the vertex boundary
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def dependentFixed (S : Finset I) (F : Finset (Finset I)) := stableSets S F \ inside S F

theorem rim_pack (S : Finset I) (F : Finset (Finset I)) {k : ℕ}
    (hk : ∀ E ∈ F, k ≤ E.card) :
    k * (dependentFixed S F).card ≤ (rim S (inside S F)).card := by
  let W := dependentFixed S F
  have hh {J} (hj : J ∈ W) : J ⊆ S ∧ Fixed F J ∧ ¬ Independent F J := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
    obtain ⟨hs,hf⟩ := mem_stable.mp hm
    exact ⟨hs,hf,fun h => hn (mem_inside.mpr ⟨hs,h⟩)⟩
  have hd : (W : Set (Finset I)).PairwiseDisjoint (basesOnRim S F) := by
    intro J hj X hx hn
    refine disjoint_left.mpr fun Y ha hb => ?_
    obtain ⟨_,h₁,h₂⟩ := mem_basis.mp ha
    obtain ⟨_,h₃,h₄⟩ := mem_basis.mp hb
    exact hn ((hh hj).2.1.ext (hh hx).2.1 h₁ h₃ h₂ h₄)
  have he : W.biUnion (basesOnRim S F) ⊆ rim S (inside S F) := by
    intro Y hy
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hy
    exact (mem_basis.mp hh).1
  refine le_trans ?_ (card_le_card he)
  rw [card_biUnion hd]
  have ht := sum_le_sum (s := W) (f := fun _ => k) (g := fun J => (basesOnRim S F J).card)
    (fun J hj => enough_bases (hh hj).1 (hh hj).2.2 hk)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at ht
  exact ht

theorem stable_count (S : Finset I) (F : Finset (Finset I)) :
    (stableSets S F).card + (rim S (inside S F)).card ≤
      (inside S F).card + (dependentFixed S F).card := by
  have he : stableSets S F ⊆
      (inside S F \ rim S (inside S F)) ∪ dependentFixed S F := by
    intro J hj
    by_cases h : J ∈ inside S F
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,off_rim h (mem_stable.mp hj).2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  have := (card_le_card he).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card (rim_in S (inside S F))
  omega

theorem fixed_le_independent (S : Finset I) (F : Finset (Finset I)) (hf : ∅ ∉ F) :
    (stableSets S F).card ≤ (inside S F).card := by
  have hh := rim_pack S F (k := 1) fun _ he => card_pos.mpr
    (nonempty_iff_ne_empty.mpr fun h => hf (h ▸ he))
  have := stable_count S F
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
