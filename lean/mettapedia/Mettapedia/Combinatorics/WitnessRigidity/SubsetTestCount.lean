import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankLinear

/-!
# Disjoint t-sets containing a prescribed subset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}

abbrev Slice (V : Type*) (t : ℕ) := {I : Finset V // I.card = t}

omit [DecidableEq V] in
theorem size : Fintype.card (Slice V t) = (Fintype.card V).choose t :=
  Fintype.card_finset_len t

theorem count (S : Finset V) (hs : S.card ≤ t) (J : Slice V t) (h : Disjoint S J.val) :
    #{I : Slice V t | S ⊆ I.val ∧ Disjoint I.val J.val} =
      (Fintype.card V - t - S.card).choose (t-S.card) := by
  let L := univ \ (J.val ∪ S)
  have sizeL : L.card = Fintype.card V - t - S.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint h.symm,
      J.property,Nat.sub_add_eq]
  rw [← sizeL,← card_powersetCard]
  refine Finset.card_bij (fun I _ => I.val \ S) ?_ ?_ ?_
  · intro I hi
    obtain ⟨_,sub,dis⟩ := mem_filter.mp hi
    refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset sub,I.property]⟩
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun e =>
      (mem_union.mp e).elim (disjoint_left.mp dis a) b⟩
  · intro I hi I' hi' e
    have a := (mem_filter.mp hi).2.1
    have b := (mem_filter.mp hi').2.1
    apply Subtype.ext
    rw [← sdiff_union_of_subset a,← sdiff_union_of_subset b,e]
  intro U hu
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hu
  have dis : Disjoint U S := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (sub a)).2 (mem_union_right _ b)
  have e : (U ∪ S).card = t := by rw [card_union_of_disjoint dis,card,Nat.sub_add_cancel hs]
  refine ⟨⟨U ∪ S,e⟩,mem_filter.mpr ⟨mem_univ _,subset_union_right,?_⟩,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (sub a)).2 (mem_union_left _ b),h⟩
  exact union_sdiff_cancel_right dis

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
