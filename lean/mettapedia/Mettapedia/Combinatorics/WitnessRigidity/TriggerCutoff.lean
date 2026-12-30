import Mettapedia.Combinatorics.WitnessRigidity.TriggerTailLoss

/-!
# At the deletion threshold all lost singleton witnesses can coincide
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def remnant (S T : Finset I) := S.powerset \ (S \ T).image (fun i => {i})

theorem remnant_in (S T : Finset I) : remnant S T ⊆ S.powerset := sdiff_subset

theorem removed_card (S T : Finset I) :
    (S.powerset \ remnant S T).card = (S \ T).card := by
  have he : S.powerset \ remnant S T = (S \ T).image (fun i => {i}) := by
    have hu : (S \ T).image (fun i => {i}) ⊆ S.powerset :=
      image_subset_iff.mpr fun _ hi => mem_powerset.mpr
        (singleton_subset_iff.mpr (mem_sdiff.mp hi).1)
    ext D
    rw [remnant,mem_sdiff,mem_sdiff]
    exact ⟨fun h => by_contra fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨hu h,fun hh => hh.2 h⟩⟩
  rw [he,card_image_iff.mpr]
  exact fun _ _ _ _ h => singleton_injective h

theorem remnant_empty (S T : Finset I) : ∅ ∈ remnant S T := by
  simp [remnant]

theorem remnant_hits (ht : T ⊆ S) : hits (remnant S T) S = T := by
  ext i
  rw [hit]
  constructor
  · rintro ⟨D,hd,he⟩
    rw [inter_eq_right.mpr (mem_powerset.mp (remnant_in _ _ hd))] at he
    subst D
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hd
    exact by_contra fun hi => hb (mem_image.mpr
      ⟨i,mem_sdiff.mpr ⟨singleton_subset_iff.mp (mem_powerset.mp ha),hi⟩,rfl⟩)
  intro hi
  refine ⟨{i},?_,inter_eq_right.mpr (singleton_subset_iff.mpr (ht hi))⟩
  simp [remnant,ht hi,hi]

theorem remnant_below (he : E ⊂ S) (T : Finset I) : hits (remnant S T) E = E := by
  obtain ⟨j,hj,hj'⟩ := SetLike.exists_of_lt he
  refine Subset.antisymm (hits_sub _ _) fun i hi => hit.mpr ⟨{j,i},?_,?_⟩
  · refine mem_sdiff.mpr ⟨mem_powerset.mpr (insert_subset hj
      (singleton_subset_iff.mpr (he.1 hi))),?_⟩
    rintro h
    obtain ⟨k,_,hu⟩ := mem_image.mp h
    have hjk : j ∈ ({k} : Finset I) := hu.symm ▸ mem_insert_self _ _
    have hik : i ∈ ({k} : Finset I) := hu.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact hj' (((mem_singleton.mp hik).trans (mem_singleton.mp hjk).symm) ▸ hi)
  ext x
  simp only [mem_inter,mem_insert,mem_singleton]
  grind

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
