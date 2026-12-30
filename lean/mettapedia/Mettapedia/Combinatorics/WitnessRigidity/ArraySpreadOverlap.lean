import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadContact

/-!
# Accounting separately for intersections inside and outside the cores
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


def overlap (G H : Finset I) (Z F : I → Finset J) :=
  ∑ i ∈ G, ∑ j ∈ H, (Z i ∩ F j).card

theorem pointwise (ha : Block G Z r P) (hb : Block G Z r Q) (hi : i ∈ P.1) (hj : j ∈ Q.1) :
    1 + (outside Z P.2 i ∩ outside Z Q.2 j).card ≤ (Z i ∩ Z j).card +
      (if Disjoint (Z i) Q.2 then 1 else 0) * (if Disjoint (Z j) P.2 then 1 else 0) := by
  have hs : outside Z P.2 i ∩ outside Z Q.2 j ⊆ Z i ∩ Z j :=
    inter_subset_inter sdiff_subset sdiff_subset
  by_cases hx : Disjoint (Z i) Q.2
  · by_cases hy : Disjoint (Z j) P.2
    · have := card_le_card hs
      simp only [hx,hy,ite_true,mul_one]
      omega
    obtain ⟨x,hj,hx'⟩ := not_disjoint_iff.mp hy
    have hh := card_lt_card (show outside Z P.2 i ∩ outside Z Q.2 j ⊂ Z i ∩ Z j from
      ⟨hs,fun h => (mem_sdiff.mp (mem_inter.mp
        (h (mem_inter.mpr ⟨ha.common i hi hx',hj⟩))).1).2 hx'⟩)
    omega
  obtain ⟨x,hi,hx'⟩ := not_disjoint_iff.mp hx
  have hh := card_lt_card (show outside Z P.2 i ∩ outside Z Q.2 j ⊂ Z i ∩ Z j from
    ⟨hs,fun h => (mem_sdiff.mp (mem_inter.mp
      (h (mem_inter.mpr ⟨hi,hb.common j hj hx'⟩))).2).2 hx'⟩)
  omega

theorem overlap_le (ha : Block G Z r P) (hb : Block G Z r Q) :
    P.1.card * Q.1.card + overlap P.1 Q.1 (outside Z P.2) (outside Z Q.2) ≤
      overlap P.1 Q.1 Z Z + (Avoid P Q Z).card * (Avoid Q P Z).card := by
  have hh := sum_le_sum (s := P.1) fun i hi => sum_le_sum (s := Q.1) fun j hj =>
    pointwise ha hb hi hj
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← sum_mul,
    overlap,Avoid,card_filter] using hh

theorem paid [Fintype J] (ht : Fintype.card J < 2^t) (hp : 0 < p)
    (h : Meeting G Z) (ha : Block G Z (p*rate t) P) (hb : Block G Z (p*rate t) Q) :
    (p-1)*(P.1.card * Q.1.card) + p*overlap P.1 Q.1 (outside Z P.2) (outside Z Q.2) ≤
      p*overlap P.1 Q.1 Z Z := by
  have he : p-1+1 = p := by omega
  linarith [Nat.mul_le_mul_left p (overlap_le ha hb),misses ht hp h ha hb,
    congrArg (· * (P.1.card * Q.1.card)) he]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
