import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadDisjoint

/-!
# Peeling a common core with a spread remainder
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


def outside (Z : I → Finset J) (T : Finset J) := fun i => Z i \ T

theorem Spread.weaken (h : Spread G Z r) (hs : s ≤ r) : Spread G Z s :=
  fun T => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)).trans (h T)

theorem Spread.restrict (h : Spread G Z (p*r)) (hs : A ⊆ G) (hp : 0 < p)
    (ha : G.card ≤ p*A.card) : Spread A Z r := by
  intro T
  rcases T.eq_empty_or_nonempty with ht|ht
  · simp [ht,through]
  have hu : through A Z T ⊆ through G Z T :=
    fun i hi => mem_filter.mpr ⟨hs (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hh : p ≤ p^T.card := by
    simpa using Nat.pow_le_pow_right hp (show 1 ≤ T.card from card_pos.mpr ht)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  apply le_trans _ ((h T).trans ha)
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hh) (card_le_card hu)

def potential (G : Finset I) (Z : I → Finset J) (r : ℕ) (T : Finset J) :=
  r^T.card * (through G Z T).card

theorem potential_empty (G : Finset I) (Z : I → Finset J) (r : ℕ) :
    potential G Z r ∅ = G.card := by simp [potential,through]

theorem spread_max (hr : 0 < r)
    (hh : ∀ S, potential G Z r S ≤ potential G Z r T) :
    Spread (through G Z T) (outside Z T) r := by
  intro X
  rcases (through (through G Z T) (outside Z T) X).eq_empty_or_nonempty with hz|hz
  · simp [hz]
  obtain ⟨i,hi⟩ := hz
  have hd : Disjoint T X :=
    disjoint_left.mpr fun _ ht hx => (mem_sdiff.mp ((mem_filter.mp hi).2 hx)).2 ht
  have hs : through (through G Z T) (outside Z T) X ⊆ through G Z (T ∪ X) := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    obtain ⟨hj,ht⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,union_subset ht (hx.trans sdiff_subset)⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hr T.card)
  apply le_trans _ (hh (T ∪ X))
  rw [potential,card_union_of_disjoint hd,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_left _ (card_le_card hs)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
