import Mettapedia.Combinatorics.WitnessRigidity.SkipSparsePairs

/-!
# Keeping distinct arms in a locally sparse graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable [Nonempty I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]

omit [Fintype B] in
theorem loss_bound (G : I → I → Prop) (D : B → Finset I) (K : Finset I) (a c : B) :
    (candidates G D K a c).card ≤ (pruned G D K a c).card +
      ((bad G D K a c).card + (bad G D K c a).card) := by
  let V := bad G D K a c ∪ bad G D K c a
  have hh : candidates G D K a c ⊆ pruned G D K a c ∪ V := by
    intro i hi
    by_cases h : i ∈ V
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))

omit [Nonempty I] in
theorem Apart.total (hd : Apart D K) : (∑ a, (D a).card) ≤ Fintype.card I := by
  have hh : Set.PairwiseDisjoint (univ : Finset B) D := by
    intro a _ c _ hn
    exact disjoint_left.mpr fun _ hi hj => hn (hd.unique hi hj)
  rw [← card_biUnion hh]
  exact card_le_univ _

theorem bad_total (hg : Sparse G k) (hd : Apart D K) (ha : ∀ a, (D a).card ≤ k) :
    (∑ a, ∑ c, (bad G D K a c).card) ≤ 2 * Fintype.card I := by
  have hh := sum_le_sum (s := univ) (fun a _ => row_bad hg hd (ha a))
  rw [← mul_sum] at hh
  exact hh.trans (Nat.mul_le_mul_left _ hd.total)

theorem prune_count (hg : Sparse G k) (hd : Apart D K)
    (ha : ∀ a, (D a).card ≤ k) (hk : 2 * K.card ≤ Fintype.card I) :
    46 * (∑ a, (centers G D K a).card) ≤
      (∑ a, ∑ c, (pruned G D K a c).card) + 280 * Fintype.card I := by
  have hu := bad_total hg hd ha
  have hv := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun c _ => loss_bound G D K a c))
  simp only [sum_add_distrib] at hv
  have he : (∑ a, ∑ c, (bad G D K c a).card) = ∑ a, ∑ c, (bad G D K a c).card :=
    sum_comm
  have hh := candidate_count G D K
  omega

omit [Nonempty I] in
theorem reach_count (hg : Sparse G k) (hd : Apart D K)
    (ha : ∀ a, (D a).card ≤ k) :
    10 * (∑ a, countTo G (D a) K) ≤
      10 * (∑ a, (centers G D K a).card) + 11 * Fintype.card I := by
  have hh := sum_le_sum (s := univ) (fun a _ => hg.first (ha a) (hd.disjoint a))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd.total) _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
