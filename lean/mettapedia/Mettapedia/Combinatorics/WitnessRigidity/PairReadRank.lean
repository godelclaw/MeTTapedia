import Mettapedia.Combinatorics.WitnessRigidity.PairReadPartition

/-!
# Rank functions of a family of columns
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I V K : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  [Module.Finite K V] {a : I → V} {U W : Submodule K V} {S T : Finset I} {i : I}

def space (K : Type*) [Field K] [Module K V] (a : I → V) (S : Finset I) :=
  Submodule.span K (a '' (S : Set I))

noncomputable def dim (K : Type*) [Field K] [Module K V] (a : I → V) (S : Finset I) :=
  finrank K (space K a S)

omit [Module.Finite K V] [DecidableEq I] in
theorem belongs (h : i ∈ S) : a i ∈ space K a S :=
  Submodule.subset_span ⟨i,h,rfl⟩

omit [Module.Finite K V] [DecidableEq I] in
theorem space_le : space K a S ≤ U ↔ ∀ i ∈ S, a i ∈ U := by
  rw [space,Submodule.span_le]
  exact ⟨fun h i hi => h ⟨i,hi,rfl⟩,by rintro h _ ⟨i,hi,rfl⟩; exact h i hi⟩

omit [Module.Finite K V] [DecidableEq I] in
theorem space_mono (h : S ⊆ T) : space K a S ≤ space K a T :=
  space_le.mpr fun _ m => belongs (h m)

omit [DecidableEq I] in
theorem dim_mono (h : S ⊆ T) : dim K a S ≤ dim K a T :=
  Submodule.finrank_mono (space_mono h)

omit [Module.Finite K V] [DecidableEq I] in
theorem dim_size (K : Type*) [Field K] [Module K V] (a : I → V) (S : Finset I) :
    dim K a S ≤ #S := by
  classical
  have t := finrank_span_le_card (R := K) (a '' (S : Set I))
  exact t.trans (by simpa using card_image_le (s := S) (f := a))

omit [DecidableEq I] in
theorem eq_space (h : S ⊆ T) (sz : dim K a T ≤ dim K a S) :
    space K a S = space K a T :=
  Submodule.eq_of_le_of_finrank_le (space_mono h) sz

theorem submodular (K : Type*) [Field K] [Module K V] [Module.Finite K V] (a : I → V) :
    Submodular (dim K a) := by
  intro A B
  have inside : space K a (A ∩ B) ≤ space K a A ⊓ space K a B :=
    le_inf (space_mono inter_subset_left) (space_mono inter_subset_right)
  have both : space K a (A ∪ B) = space K a A ⊔ space K a B := by
    rw [space,coe_union,Set.image_union,Submodule.span_union]
    rfl
  unfold dim
  rw [both]
  exact (Nat.add_le_add_left (Submodule.finrank_mono inside) _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq ..)

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
