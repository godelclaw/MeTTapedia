import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeDigits

/-!
# Directed information missing from an observation family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


def Deficit (V : Finset (Finset I)) (i j : I) := i ≠ j ∧ column V i ⊆ column V j

def Repairs (V A : Finset (Finset I)) :=
  ∀ i j, Deficit V i j → ∃ T ∈ A, i ∈ T ∧ j ∉ T

theorem deficit_iff :
    Deficit V i j ↔ i ≠ j ∧ ∀ T ∈ V, i ∈ T → j ∈ T := by
  constructor
  · intro h
    exact ⟨h.1,fun T ht hi => column_mem.mp
      (h.2 (column_mem.mpr hi : (⟨T,ht⟩ : ↥V) ∈ column V i))⟩
  intro h
  exact ⟨h.1,fun r hr => column_mem.mpr (h.2 _ r.property (column_mem.mp hr))⟩

theorem repairs_iff : Repairs V A ↔ ArrayAssembly.Separates (V ∪ A) := by
  constructor
  · intro h i j hn
    by_cases hd : Deficit V i j
    · obtain ⟨T,ht,hh⟩ := h _ _ hd
      exact ⟨_,mem_union_right _ ht,hh⟩
    rw [deficit_iff] at hd
    have hh : ¬ ∀ T ∈ V, i ∈ T → j ∈ T := fun h => hd ⟨hn,h⟩
    push Not at hh
    obtain ⟨T,ht,hT⟩ := hh
    exact ⟨_,mem_union_left _ ht,hT⟩
  intro h i j hd
  obtain ⟨T,ht,hi,hj⟩ := h i j hd.1
  exact ⟨T,(mem_union.mp ht).resolve_left (fun hm => hj ((deficit_iff.mp hd).2 T hm hi)),hi,hj⟩

theorem repairs_of_code [Fintype K] (S : Finset I) (f : I → K) (hu : 0 < u)
    (hd : 0 < d) (ht : Fintype.card K ≤ t^d)
    (he : ∀ i j, Deficit V i j → i ∈ S ∧ (j ∉ S ∨ f i ≠ f j)) :
    ∃ A, Repairs V A ∧ (∀ T ∈ A, T.card ≤ u) ∧ A.card*u ≤ d*(S.card+t*(u-1)) := by
  obtain ⟨A,h,hc⟩ := code S f hu hd ht
  exact ⟨A,fun i j hh => h.separates _ (he i j hh).1 _ (he i j hh).2,h.small,hc⟩

theorem Repairs.obligatory (h : Repairs V A) (hw : ∀ T ∈ A, T.card ≤ u)
    (he : ∀ i ∈ S, ∃ j, Deficit V i j) :
    S.card ≤ A.card*u := by
  have hh : S ⊆ A.biUnion id := by
    intro i hi
    obtain ⟨j,hj⟩ := he i hi
    obtain ⟨T,ht,hm,_⟩ := h i j hj
    exact mem_biUnion.mpr ⟨T,ht,hm⟩
  exact (card_le_card hh).trans (card_biUnion_le.trans
    ((sum_le_sum hw).trans_eq (by simp)))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
