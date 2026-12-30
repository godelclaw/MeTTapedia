import Mettapedia.Combinatorics.WitnessRigidity.TriggerInterior

/-!
# Few deletions force a target to be its own unique source
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def blocker (E : Finset I) (j i : I) := if i ∈ E then ({i} : Finset I) else {j,i}

theorem blocker_inj (hj : j ∈ E) : Function.Injective (blocker E j) := by
  intro i k he
  have hh : i ∈ blocker E j k := he ▸ (show i ∈ blocker E j i by simp [blocker]; split <;> simp)
  have hk : k ∈ blocker E j i := he.symm ▸ (show k ∈ blocker E j k by simp [blocker]; split <;> simp)
  unfold blocker at hh hk
  split_ifs at hh hk <;> simp only [mem_singleton,mem_insert] at hh hk <;> grind

theorem CanSend.cost (h : CanSend F E T) (he : E ⊆ S) (hne : E ≠ T) :
    (S \ T).card ≤ (S.powerset \ F).card := by
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr
    (mt sdiff_eq_empty_iff_subset.mp (fun hu => hne (Subset.antisymm hu h.2)))
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  refine card_le_card_of_injOn (blocker E j) ?_ (blocker_inj hj).injOn
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨mem_powerset.mpr ?_,?_⟩
  · unfold blocker
    split
    · exact singleton_subset_iff.mpr hi
    exact insert_subset (he hj) (singleton_subset_iff.mpr hi)
  intro hf
  unfold blocker at hf
  split at hf
  next ha =>
    exact hi' (h.1 (hit.mpr ⟨_,hf,inter_eq_right.mpr (singleton_subset_iff.mpr ha)⟩))
  next ha =>
    apply hj'
    refine h.1 (hit.mpr ⟨_,hf,?_⟩)
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    grind

theorem incoming_dense (ht : T ⊆ S) (hm : (S.powerset \ F).card < (S \ T).card) :
    incoming S F T = (avoid F T).card := by
  have he : S.powerset.filter (fun E => CanSend F E T) = {T} := by
    ext E
    rw [mem_filter,mem_powerset,mem_singleton]
    exact ⟨fun h => by_contra fun hn => hm.not_ge (h.2.cost h.1 hn),by
      rintro rfl
      exact ⟨ht,hits_sub _ _,Subset.refl _⟩⟩
  rw [incoming,he,sum_singleton]

theorem unused_dense (hf : F ⊆ S.powerset) (ht : T ⊆ S)
    (hm : (S.powerset \ F).card < (S \ T).card) :
    unused S F T = (avoid (S.powerset \ F) T).card := by
  rw [← interior_charge (V := S.powerset) ht
    (fun i hi => mem_powerset.mpr (insert_subset hi ht)) hf,
    charge,all_neighbors ht (fun i hi => mem_powerset.mpr (insert_subset hi ht)),
    at_self,unused,incoming_dense ht hm]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
