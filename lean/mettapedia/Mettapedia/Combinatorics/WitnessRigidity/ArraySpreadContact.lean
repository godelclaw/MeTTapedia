import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadVolume

/-!
# Forcing an intersection through at least one core
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


def Avoid (P Q : Finset I × Finset J) (Z : I → Finset J) :=
  P.1.filter fun i => Disjoint (Z i) Q.2

def Meeting (G : Finset I) (Z : I → Finset J) :=
  ∀ i ∈ G, ∀ j ∈ G, ∃ x ∈ Z i, x ∈ Z j

theorem Block.avoiding (h : Block G Z (p*r) P) (hp : 0 < p)
    (hh : P.1.card < p * (Avoid P Q Z).card) :
    (Avoid P Q Z).Nonempty ∧ Spread (Avoid P Q Z) (outside Z P.2) r := by
  refine ⟨?_,h.spread.restrict (filter_subset ..) hp hh.le⟩
  by_contra! he
  rw [he,card_empty,mul_zero] at hh
  omega

theorem contact [Fintype J] (ht : Fintype.card J < 2^t) (hp : 0 < p)
    (h : Meeting G Z) (ha : Block G Z (p*rate t) P) (hb : Block G Z (p*rate t) Q) :
    p * (Avoid P Q Z).card ≤ P.1.card ∨ p * (Avoid Q P Z).card ≤ Q.1.card := by
  by_contra! hh
  obtain ⟨he,hf⟩ := ha.avoiding hp hh.1
  obtain ⟨hg,hk⟩ := hb.avoiding hp hh.2
  obtain ⟨i,hi,j,hj,hd⟩ := hf.cross hk he hg ht
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  obtain ⟨hj,hy⟩ := mem_filter.mp hj
  obtain ⟨x,hi,hj⟩ := h i (ha.sub hi) j (hb.sub hj)
  exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hi,disjoint_left.mp hy hj⟩)
    (mem_sdiff.mpr ⟨hj,disjoint_left.mp hx hi⟩)

theorem misses [Fintype J] (ht : Fintype.card J < 2^t) (hp : 0 < p)
    (h : Meeting G Z) (ha : Block G Z (p*rate t) P) (hb : Block G Z (p*rate t) Q) :
    p * ((Avoid P Q Z).card * (Avoid Q P Z).card) ≤ P.1.card * Q.1.card := by
  rcases contact ht hp h ha hb with hl|hl
  · rw [← mul_assoc]
    exact Nat.mul_le_mul hl (card_filter_le ..)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (card_filter_le ..) hl

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
