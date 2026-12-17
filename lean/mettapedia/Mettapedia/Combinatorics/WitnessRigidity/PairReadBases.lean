import Mettapedia.Combinatorics.WitnessRigidity.PairReadRank

/-!
# A minimal violation has odd size and two disjoint spanning sets

Removing any specified index leaves exactly twice the rank many
columns. An integral partition then gives a spanning set on each side.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I V K : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  [Module.Finite K V] {a : I → V} {U W : Submodule K V} {S T : Finset I} {i : I}

def Over (K : Type*) [Field K] [Module K V] (a : I → V) (S : Finset I) :=
  2 * dim K a S < #S

omit [DecidableEq I] in
theorem minimal {P : Finset I → Prop} (h : P S) :
    ∃ C ⊆ S, P C ∧ ∀ T ⊂ C, ¬P T := by
  classical
  let L := S.powerset.filter P
  obtain ⟨C,m,sm⟩ := L.exists_min_image card ⟨S,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨p,q⟩ := mem_filter.mp m
  have sub := mem_powerset.mp p
  refine ⟨C,sub,q,fun T ht v => (card_lt_card ht).not_ge (sm T ?_)⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans sub),v⟩

theorem over_size (big : Over K a S) (small : ∀ T ⊂ S, ¬Over K a T) :
    #S = 2 * dim K a S + 1 := by
  unfold Over at big small
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
  have := small _ (erase_ssubset hi)
  have := dim_mono (K := K) (a := a) (erase_subset i S)
  have := card_erase_add_one hi
  omega

theorem bases (big : Over K a S) (small : ∀ T ⊂ S, ¬Over K a T) (hi : i ∈ S) :
    ∃ A B, A ∪ B = S.erase i ∧ Disjoint A B ∧
      space K a A = space K a S ∧ space K a B = space K a S := by
  have sz := over_size big small
  have t := card_erase_add_one hi
  have p := submodular K a
  obtain ⟨A,B,e,d,r⟩ := partition_score (S := S.erase i) (b := 0) p p (by
    intro T ht
    have := small T (Finset.ssubset_of_subset_of_ssubset ht (erase_ssubset hi))
    unfold Over at this
    omega)
  have s : A ∪ B ⊆ S := e ▸ erase_subset i S
  have u := subset_union_left (s₁ := A) (s₂ := B)
  have v := subset_union_right (s₁ := A) (s₂ := B)
  have := dim_mono (K := K) (a := a) (u.trans s)
  have := dim_mono (K := K) (a := a) (v.trans s)
  exact ⟨A,B,e,d,eq_space (u.trans s) (by omega),eq_space (v.trans s) (by omega)⟩

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
