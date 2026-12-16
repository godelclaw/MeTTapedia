import Mettapedia.Combinatorics.WitnessRigidity.TernaryWidth

/-!
# Lower bounds from partially shared checks

Reserve any set of shared checked labels. Allocate some additional
observations to the left and two more to the right. Extra observations
cannot hurt, since refining either view preserves every distinction.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {J : Type*} [DecidableEq J] {M S T H B Z L R : Finset J} {a : F} {j : J} {r : ℕ}

theorem select_left {l r : ℕ} (ht : l ≤ T.card) (hs : r ≤ S.card)
    (hu : l+r ≤ (T ∪ S).card) :
    ∃ L ⊆ T, L.card = l ∧ r ≤ (S \ L).card := by
  by_cases h : l ≤ (T \ S).card
  · obtain ⟨L,hL,he⟩ := exists_subset_card_eq h
    have e : S \ L = S := by
      exact sdiff_eq_self_of_disjoint (disjoint_sdiff_self_right.mono_right hL)
    exact ⟨L,hL.trans sdiff_subset,he,by rwa [e]⟩
  obtain ⟨L,hl,hL,he⟩ := exists_subsuperset_card_eq sdiff_subset (not_le.mp h).le ht
  have e : S \ L ∪ L = T ∪ S := by
    rw [sdiff_union_self_eq_union,union_comm S]
    exact Subset.antisymm (union_subset_union hL (Subset.refl _))
      (by rw [← sdiff_union_self_eq_union (s := T) (t := S)]
          exact union_subset_union hl (Subset.refl _))
  have ec := congrArg Finset.card e
  rw [card_union_of_disjoint disjoint_sdiff_self_left,he] at ec
  exact ⟨L,hL,he,by omega⟩

theorem ternaryWidth.witness (cover : M ⊆ T ∪ S) (check : H ⊆ M)
    (b : B ⊆ H ∩ (T ∩ S)) (hl : L ⊆ (T ∩ H) \ B)
    (hr : 2 ≤ (((S ∩ H) \ B) \ L).card) (a : F) :
    2^B.card * min 3 (L.card+1) ≤ ternaryWidth M H T S a := by
  let T' := (M \ S) ∪ B ∪ L
  let S' := S \ L
  have ht : T' ⊆ T := by
    intro i hi
    rcases (mem_union.mp hi) with h|h
    · rcases (mem_union.mp h) with e|e
      · obtain ⟨hm,hs⟩ := mem_sdiff.mp e
        exact (mem_union.mp (cover hm)).resolve_right hs
      · exact (mem_inter.mp (mem_inter.mp (b e)).2).1
    · exact (mem_inter.mp (mem_sdiff.mp (hl h)).1).1
  have hp : M ⊆ T' ∪ S' := by
    intro i hi
    by_cases h : i ∈ L
    · exact mem_union_left _ (mem_union_right _ h)
    by_cases hs : i ∈ S
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hs,h⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,hs⟩)))
  have hb : B ⊆ M ∩ (T' ∩ S') := by
    intro i hi
    obtain ⟨hh,ht⟩ := mem_inter.mp (b hi)
    exact mem_inter.mpr ⟨check hh,mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ hi),
      mem_sdiff.mpr ⟨(mem_inter.mp ht).2,fun e => (mem_sdiff.mp (hl e)).2 hi⟩⟩⟩
  have hL : L ⊆ ((M ∩ T') \ S') ∩ H := by
    intro i hi
    have e := (mem_inter.mp (mem_sdiff.mp (hl hi)).1).2
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨check e,mem_union_right _ hi⟩,
      fun h => (mem_sdiff.mp h).2 hi⟩,e⟩
  have hR : 2 ≤ ((M \ T') ∩ H).card := by
    apply hr.trans
    apply card_le_card
    intro i hi
    simp only [mem_sdiff,mem_inter] at hi
    simp only [T',mem_sdiff,mem_union,mem_inter]
    exact ⟨⟨check hi.1.1.2,by tauto⟩,hi.1.1.2⟩
  refine le_trans ?_ (width_mono hp ht (show S' ⊆ S from sdiff_subset) (checks H) a)
  change _ ≤ ternaryWidth M H T' S' a
  rw [ternaryWidth.full_right hR]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (card_le_card hb))
    (min_le_min_left _ (Nat.add_le_add_right (card_le_card hL) _))

theorem ternaryWidth.allocate (cover : M ⊆ T ∪ S) (check : H ⊆ M)
    (b : B ⊆ H ∩ (T ∩ S)) (hl : r + B.card ≤ (T ∩ H).card)
    (hr : 2 + B.card ≤ (S ∩ H).card) (ht : r+2+B.card ≤ H.card) (a : F) :
    2^B.card * min 3 (r+1) ≤ ternaryWidth M H T S a := by
  have ht' : B ⊆ T ∩ H :=
    subset_inter (b.trans (inter_subset_right.trans inter_subset_left)) (b.trans inter_subset_left)
  have hs' : B ⊆ S ∩ H :=
    subset_inter (b.trans (inter_subset_right.trans inter_subset_right)) (b.trans inter_subset_left)
  have hu : (T ∩ H) \ B ∪ (S ∩ H) \ B = H \ B := by
    rw [← union_sdiff_distrib,← union_inter_distrib_right,inter_eq_right.mpr (check.trans cover)]
  obtain ⟨L,he,hn,hs⟩ := select_left (l := r) (r := 2)
    (T := (T ∩ H) \ B) (S := (S ∩ H) \ B)
    (by rw [card_sdiff_of_subset ht']; omega) (by rw [card_sdiff_of_subset hs']; omega)
    (by rw [hu,card_sdiff_of_subset (b.trans inter_subset_left)]; omega)
  rw [← hn]
  exact ternaryWidth.witness cover check b he hs a

theorem ternaryWidth.three (cover : M ⊆ T ∪ S) (check : H ⊆ M)
    (hl : 2 ≤ (T ∩ H).card) (hr : 2 ≤ (S ∩ H).card) (ht : 4 ≤ H.card) (a : F) :
    3 ≤ ternaryWidth M H T S a := by
  simpa using ternaryWidth.allocate cover check (empty_subset _) (r := 2)
    (by simpa) (by simpa) (by simpa) a

theorem ternaryWidth.split (cover : M ⊆ T ∪ S) (check : H ⊆ M)
    (hj : j ∈ H) (hT : j ∈ T) (hS : j ∈ S)
    (hl : r+1 ≤ (T ∩ H).card) (hr : r+1 ≤ (S ∩ H).card)
    (hp : 0 < r) (ht : r+3 ≤ H.card) (a : F) :
    2 * min 3 (r+1) ≤ ternaryWidth M H T S a := by
  have hb : {j} ⊆ H ∩ (T ∩ S) := by simp [hj,hT,hS]
  by_cases hh : 3 ≤ (S ∩ H).card
  · simpa using ternaryWidth.allocate cover check hb (r := r)
      (by simpa) (by simpa) (by simp; omega) a
  have hh' : 3 ≤ (T ∩ H).card := by
    have hc := card_union_add_card_inter (T ∩ H) (S ∩ H)
    rw [← union_inter_distrib_right,inter_eq_right.mpr (check.trans cover)] at hc
    have hz : 0 < (T ∩ H ∩ (S ∩ H)).card :=
      card_pos.mpr ⟨j,by simp [hj,hT,hS]⟩
    omega
  rw [ternaryWidth.swap cover]
  have h' : M ⊆ S ∪ T := by rwa [union_comm]
  simpa using ternaryWidth.allocate h' check (show {j} ⊆ H ∩ (S ∩ T) by simp [hj,hT,hS])
    (r := r) (by simpa) (by simpa) (by simp; omega) a

end Mettapedia.Combinatorics.WitnessRigidity
