import Mettapedia.Combinatorics.WitnessRigidity.PairGroundBoundary

/-!
# Encoding a row and an absent set by the first imperfect row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def square (R : Finset I) (t : ℕ) := R.powersetCard t ×ˢ R.powersetCard t

def box (C : Finset I → Finset I) (t : ℕ) (B : Finset I) :=
  ((region C B).powersetCard t).biUnion fun W => square (B ∪ W) t

def factor (t : ℕ) := ((2*t).choose t)^2

theorem box_mem (hs : B ⊆ A ∪ T) (hu : A ∪ T ⊆ region C B)
    (ha : A.card = t) (ht : T.card = t) (hb : B.card = t) :
    (A,T) ∈ box C t B := by
  have hh : ((A ∪ T) \ B).card ≤ t := by
    rw [card_sdiff_of_subset hs]
    have := card_union_le A T
    omega
  obtain ⟨W,hw,hw',hc⟩ := exists_subsuperset_card_eq
    (sdiff_subset.trans hu) hh (hb.ge.trans (card_le_card (hs.trans hu)))
  have he : A ∪ T ⊆ B ∪ W := by
    intro i hi
    by_cases h : i ∈ B
    · exact mem_union_left _ h
    exact mem_union_right _ (hw (mem_sdiff.mpr ⟨hi,h⟩))
  exact mem_biUnion.mpr ⟨W,mem_powersetCard.mpr ⟨hw',hc⟩,mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_union_left.trans he,ha⟩,
      mem_powersetCard.mpr ⟨subset_union_right.trans he,ht⟩⟩⟩

theorem square_bound (hs : R.card ≤ 2*t) : (square R t).card ≤ factor t := by
  rw [square,card_product,card_powersetCard,factor,sq]
  exact Nat.mul_le_mul (Nat.choose_le_choose _ hs) (Nat.choose_le_choose _ hs)

theorem Rows.box_size (h : Rows G C t D) (hb : B ∈ G) :
    (box C t B).card ≤ D^t * factor t := by
  have hh (W) (hw : W ∈ (region C B).powersetCard t) :
      (square (B ∪ W) t).card ≤ factor t := by
    apply square_bound
    have := (mem_powersetCard.mp hw).2
    have := h.size B hb
    have := card_union_le B W
    omega
  apply card_biUnion_le.trans
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul,card_powersetCard]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_choose _ (h.region_le hb)).trans
    (Nat.choose_le_pow _ _))

theorem Rows.encode (h : Rows G C t D) (ha : A ∈ cluster G C R)
    (ht : T ∈ absent G C t R) :
    (A,T) ∈ (costly G C 1).biUnion (box C t) := by
  obtain ⟨B,hb,hs,hu⟩ := h.boundary ha ht
  exact mem_biUnion.mpr ⟨B,hb,box_mem hs hu (h.size _ (mem_cluster.mp ha).1)
    (mem_powersetCard.mp (mem_sdiff.mp ht).1).2 (h.size _ (mem_filter.mp hb).1)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
