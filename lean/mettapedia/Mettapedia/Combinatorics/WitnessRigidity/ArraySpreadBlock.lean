import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadCore

/-!
# A block that captures a prescribed fraction of the remaining indices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


structure Block (G : Finset I) (Z : I → Finset J) (r : ℕ) (P : Finset I × Finset J) : Prop where
  live : P.1.Nonempty
  sub : P.1 ⊆ G
  common : ∀ i ∈ P.1, P.2 ⊆ Z i
  spread : Spread P.1 (outside Z P.2) r

theorem Block.enlarge (h : Block A Z r P) (hs : A ⊆ G) : Block G Z r P :=
  ⟨h.live,h.sub.trans hs,h.common,h.spread⟩

theorem extract [Fintype J] (ha : G.Nonempty) (hz : ∀ i ∈ G, (Z i).card ≤ d)
    (hr : 0 < r) :
    ∃ P, Block G Z r P ∧ G.card ≤ r^d * P.1.card := by
  obtain ⟨T,_,ht⟩ := exists_max_image univ (potential G Z r) univ_nonempty
  have he : G.card ≤ potential G Z r T :=
    (potential_empty G Z r).symm.le.trans (ht _ (mem_univ _))
  have hl : (through G Z T).Nonempty := by
    by_contra! h
    rw [potential,h,card_empty,mul_zero] at he
    exact (card_pos.mpr ha).not_ge he
  refine ⟨(through G Z T,T),⟨hl,filter_subset ..,fun _ hi => (mem_filter.mp hi).2,
    spread_max hr (fun S => ht S (mem_univ _))⟩,he.trans ?_⟩
  obtain ⟨i,hi⟩ := hl
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr ((card_le_card hs).trans (hz i hi)))

def mass (L : Finset (Finset I × Finset J)) := ∑ P ∈ L, P.1.card

structure Packed (G : Finset I) (Z : I → Finset J) (r p n d : ℕ)
    (L : Finset (Finset I × Finset J)) : Prop where
  block : ∀ P ∈ L, Block G Z r P
  large : ∀ P ∈ L, n ≤ p * r^d * P.1.card
  budget : ∀ f : I → ℕ, ∑ P ∈ L, ∑ i ∈ P.1, f i ≤ ∑ i ∈ G, f i
  remainder : p * G.card ≤ p * mass L + n

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
