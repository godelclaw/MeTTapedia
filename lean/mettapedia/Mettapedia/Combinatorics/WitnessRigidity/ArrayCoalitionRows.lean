import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionEquality

/-!
# A column against a coalition in an arbitrary pair cover
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]

def rivals (V : Finset (Finset I)) (i : I) (x : ↥V) (j : I) := i ≠ j ∧ j ∈ x.val

def privateRows (V : Finset (Finset I)) (i : I) (S : Finset I) :=
  exposed (column V i) (rivals V i) S

omit [Fintype I] in
theorem private_mem {x : ↥V} (hi : i ∉ S) :
    x ∈ privateRows V i S ↔ i ∈ x.val ∧ Disjoint x.val S := by
  rw [privateRows,mem_exposed,column_mem,disjoint_right]
  exact and_congr_right fun _ => ⟨fun h j hj hx =>
    h j hj ⟨fun he => hi (he.symm ▸ hj),hx⟩,fun h j hj hx => h hj hx.2⟩


omit [Fintype I] in
theorem private_width (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (x : ↥V) (hx : x ∈ column V i) :
    (x.val \ insert i S).card ≤ (k-2) + if x ∈ privateRows V i S then 1 else 0 := by
  have ha := hw _ x.property
  have hb := column_mem.mp hx
  have hc : x.val \ insert i S ⊆ x.val \ ({i} : Finset I) :=
    sdiff_subset_sdiff (Subset.refl _) (singleton_subset_iff.mpr (mem_insert_self ..))
  split_ifs with h
  · apply (card_le_card hc).trans
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hb),card_singleton]
    omega
  have hh : ¬∀ j ∈ S, ¬rivals V i x j := fun hh => h (mem_exposed.mpr ⟨hx,hh⟩)
  push Not at hh
  obtain ⟨j,hj,hij,hj'⟩ := hh
  have hs : ({i,j} : Finset I) ⊆ insert i S := insert_subset_insert _ (singleton_subset_iff.mpr hj)
  apply (card_le_card (sdiff_subset_sdiff (Subset.refl x.val) hs)).trans
  rw [card_sdiff_of_subset (insert_subset hb (singleton_subset_iff.mpr hj')),card_pair hij]
  omega

theorem outsiders (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (i : I) (S : Finset I) :
    Fintype.card I ≤ S.card+1+(k-2)*(column V i).card+(privateRows V i S).card := by
  have hc : (univ : Finset I) ⊆ insert i S ∪
      (column V i).biUnion (fun x => x.val \ insert i S) := by
    intro j _
    by_cases hj : j ∈ insert i S
    · exact mem_union_left _ hj
    obtain ⟨T,ht,hi,hj'⟩ := hv i j (fun he => hj (mem_insert.mpr (.inl he.symm)))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨⟨T,ht⟩,column_mem.mpr hi,mem_sdiff.mpr ⟨hj',hj⟩⟩)
  have he := sum_le_sum (s := column V i) (private_width (S := S) hk hw)
  have hs : privateRows V i S ⊆ column V i := fun _ h => (mem_exposed.mp h).1
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,
    filter_mem_eq_inter,inter_eq_right.mpr hs,mul_one] at he
  rw [← card_univ]
  apply (card_le_card hc).trans
  apply (card_union_le ..).trans
  rw [add_assoc (S.card+1),mul_comm]
  exact Nat.add_le_add (card_insert_le ..) (card_biUnion_le.trans he)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
