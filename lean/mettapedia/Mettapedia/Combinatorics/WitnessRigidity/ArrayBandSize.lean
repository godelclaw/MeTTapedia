import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandBlocks

/-!
# Small score classes and the order they preserve
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


def group (H : Finset I) (f : I → ℕ) (k : ℕ) := H.filter fun i => f i = k

structure Clusters (H : Finset I) (Z : I → Finset J) (u b : ℕ) (f : I → ℕ) : Prop where
  bound : ∀ k, (group H f k).card ≤ 4*u
  coherent : ∀ i ∈ H, ∀ j ∈ H, Z i ⊆ Z j → (Z j).card ≤ (Z i).card + b → f i = f j

variable [Fintype J]

theorem local_size (hw : ∀ x, degree G Z x ≤ u)
    (hl : 0 < l) (hi : 4*l^2 ≤ (Z i).card) (ht : hits G Z i l w X ≤ 2*u) :
    (G.filter fun j => X ∈ close (Z i) (Z j) w).card ≤ 4*u := by
  let A := (G \ near G Z i l).filter fun j => X ∈ close (Z i) (Z j) w
  have hs : (G.filter fun j => X ∈ close (Z i) (Z j) w) ⊆ near G Z i l ∪ A := by
    intro j hj
    obtain ⟨hg,hc⟩ := mem_filter.mp hj
    by_cases h : j ∈ near G Z i l
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,h⟩,hc⟩)
  apply (card_le_card hs).trans
  apply (card_union_le ..).trans
  have hh : A.card ≤ 2*u := ht
  have he := near_bound hw hl hi
  omega

theorem classes (hw : ∀ x, degree G Z x ≤ u)
    (hl : 0 < l) (hg : H ⊆ G) (hh : ∀ i ∈ H, 4*l^2 ≤ (Z i).card)
    (ht : ∀ i ∈ H, hits G Z i l w X ≤ 2*u)
    (hp : 0 < w) (hc : ∀ i ∈ H, b ≤ (count X (Z i)+a)%w) :
    Clusters H Z u b (fun i => (count X (Z i)+a)/w) := by
  constructor
  · intro k
    rcases (group H (fun i => (count X (Z i)+a)/w) k).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi⟩ := h
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    apply le_trans _ (local_size hw hl (hh _ hi) (ht _ hi))
    apply card_le_card
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hg hj,mem_filter.mpr ⟨mem_univ _,narrow hp (he.trans hj'.symm)⟩⟩
  intro i hi j hj hs ha
  obtain ⟨hd,he⟩ := aligned X hs ha
  exact adjacent hp (Nat.add_le_add_right hd a) (by omega) (hc j hj)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
