import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadPacking

/-!
# Counting short residuals inside all blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


def volume (m l : ℕ) := ∑ j ∈ range l, m.choose j

def weight (A : Finset I) (Z : I → Finset J) := ∑ i ∈ A, (Z i).card

def remaining (Z : I → Finset J) (L : Finset (Finset I × Finset J)) :=
  ∑ P ∈ L, weight P.1 (outside Z P.2)

theorem Block.inj (h : Block G Z r P) (hi : Set.InjOn Z G) :
    Set.InjOn (outside Z P.2) P.1 := by
  intro i ha j hb he
  apply hi (h.sub ha) (h.sub hb)
  exact (sdiff_union_of_subset (h.common i ha)).symm.trans
    ((congrArg (· ∪ P.2) he).trans (sdiff_union_of_subset (h.common j hb)))

variable [Fintype J]

theorem short_count (hi : Set.InjOn Z G) (l : ℕ) :
    (G.filter fun i => (Z i).card < l).card ≤ volume (Fintype.card J) l := by
  let W := (univ : Finset J)
  let A := G.filter fun i => (Z i).card < l
  have he : A.image Z ⊆ (range l).biUnion W.powersetCard := by
    intro S hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (mem_filter.mp hi).2,
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have hl := (card_le_card he).trans card_biUnion_le
  rw [card_image_of_injOn (hi.mono (show (A : Set I) ⊆ G from filter_subset ..))] at hl
  simpa only [volume,W,card_powersetCard,card_univ] using hl

theorem short_weight (hi : Set.InjOn Z G) (l : ℕ) :
    l*G.card ≤ weight G Z + l*volume (Fintype.card J) l := by
  have he := sum_le_sum (s := G) fun i _ =>
    show l ≤ (Z i).card + l*(if (Z i).card < l then 1 else 0) by split <;> simp; omega
  rw [sum_const,smul_eq_mul,mul_comm G.card,sum_add_distrib,← mul_sum,← card_filter] at he
  exact he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left l (short_count hi _)) _)

theorem Packed.weight (h : Packed G Z r p n d L) (hi : Set.InjOn Z G)
    (hg : G.card ≤ n) (hn : 0 < n) (l : ℕ) :
    l * mass L ≤ remaining Z L + p*r^d * (l*volume (Fintype.card J) l) := by
  have he := sum_le_sum (s := L) fun P hp => short_weight ((h.block P hp).inj hi) l
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at he
  exact he.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.count hg hn)) _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
