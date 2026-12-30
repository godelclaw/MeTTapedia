import Mettapedia.Combinatorics.WitnessRigidity.TriggerDense

/-!
# Exact cost of deleting a small number of assignments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


variable {W : Finset (Finset I)}

theorem small_targets (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (hw : W ⊆ V) (hm : ∀ T ∈ W, (S.powerset \ F).card < (S \ T).card) :
    ∑ D ∈ S.powerset \ F, (avoid W D).card ≤ shortfall S F V := by
  have he : (∑ T ∈ W, (avoid (S.powerset \ F) T).card) = ∑ T ∈ W, unused S F T :=
    sum_congr rfl fun _ ht => (unused_dense hf (mem_powerset.mp (hv (hw ht))) (hm _ ht)).symm
  have hu : (∑ T ∈ W, unused S F T) ≤ ∑ T ∈ V, unused S F T :=
    sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => Nat.zero_le _)
  rw [← exchange,he,shortfall]
  have := contributions hf hv
  omega

omit [Fintype I] in
theorem deletion_sum (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    (∑ T ∈ V, (avoid (S.powerset \ F) T).card) +
      (∑ T ∈ V, (avoid F T).card) = space S V := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  have ht' := mem_powerset.mp (hv ht)
  have h (i) (hi : i ∈ S) := mem_powerset.mpr (insert_subset hi ht')
  rw [← interior_charge ht' h hf,charge,all_neighbors ht' h,at_self]
  exact Nat.sub_add_cancel (by rw [← card_powerset]; exact card_le_card (avoid_in hf _))

omit [Fintype I] in
theorem deletion_bound (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    shortfall S F V ≤ ∑ D ∈ S.powerset \ F, (avoid V D).card := by
  have hg : V ⊆ S.powerset.filter (fun E => 0 < (targets V F E).card) := by
    intro T ht
    exact mem_filter.mpr ⟨hv ht,card_pos.mpr
      ⟨_,mem_targets.mpr ⟨ht,hits_sub _ _,Subset.refl _⟩⟩⟩
  have hp : (∑ T ∈ V, (avoid F T).card) ≤ possible S F V :=
    sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => Nat.zero_le _)
  have := deletion_sum hf hv
  rw [← exchange,shortfall]
  omega

theorem exact_deletions (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (hm : ∀ T ∈ V, (S.powerset \ F).card < (S \ T).card) :
    shortfall S F V = ∑ D ∈ S.powerset \ F, (avoid V D).card :=
  le_antisymm (deletion_bound hf hv) (small_targets hf hv (Subset.refl _) hm)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
