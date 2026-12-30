import Mettapedia.Combinatorics.WitnessRigidity.TriggerLayers

/-!
# All ways to retain some active sites while keeping the singleton hits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}


def CanSend (F : Finset (Finset I)) (E T : Finset I) := hits F E ⊆ T ∧ T ⊆ E

def incoming (S : Finset I) (F : Finset (Finset I)) (T : Finset I) :=
  ∑ E ∈ S.powerset.filter (fun E => CanSend F E T), (avoid F E).card

theorem hits_sub (F : Finset (Finset I)) (E : Finset I) : hits F E ⊆ E :=
  filter_subset _ _

theorem on_slice (hd : Disjoint T E) (F : Finset (Finset I)) :
    hits (avoid F T) E = hits F (T ∪ E) \ T := by
  ext i
  rw [mem_sdiff,hit,hit]
  constructor
  · rintro ⟨R,hR,he⟩
    obtain ⟨hr,ht⟩ := mem_avoid.mp hR
    exact ⟨⟨R,hr,by rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp ht,
      empty_union,he]⟩,disjoint_right.mp hd (mem_inter.mp
        (he.symm ▸ mem_singleton_self _ : i ∈ E ∩ R)).1⟩
  rintro ⟨⟨R,hr,he⟩,hi⟩
  have ht : Disjoint T R := by
    refine disjoint_left.mpr fun j hj hu => hi ?_
    have hj' : j ∈ (T ∪ E) ∩ R := mem_inter.mpr ⟨mem_union_left _ hj,hu⟩
    exact mem_singleton.mp (he ▸ hj') ▸ hj
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp ht,empty_union] at he
  exact ⟨R,mem_avoid.mpr ⟨hr,ht⟩,he⟩

theorem can_union (hd : Disjoint T E) (F : Finset (Finset I)) :
    CanSend F (T ∪ E) T ↔ hits (avoid F T) E = ∅ := by
  rw [on_slice hd,sdiff_eq_empty_iff_subset,CanSend,and_iff_left subset_union_left]

theorem sources (ht : T ⊆ S) (F : Finset (Finset I)) :
    S.powerset.filter (fun E => CanSend F E T) =
      (((S \ T).powerset).filter (fun E => hits (avoid F T) E = ∅)).image (T ∪ ·) := by
  ext E
  simp only [mem_filter,mem_powerset,mem_image]
  constructor
  · rintro ⟨hs,hc⟩
    refine ⟨E \ T,⟨sdiff_subset_sdiff hs (Subset.refl _),?_⟩,union_sdiff_of_subset hc.2⟩
    rw [← can_union disjoint_sdiff_self_right,union_sdiff_of_subset hc.2]
    exact hc
  rintro ⟨U,⟨hu,hh⟩,rfl⟩
  exact ⟨union_subset ht (hu.trans sdiff_subset),
    (can_union (disjoint_right.mpr fun _ hj => (mem_sdiff.mp (hu hj)).2) _).mpr hh⟩

theorem cancel_union (hu : U ⊆ S \ T) (he : E ⊆ S \ T) (h : T ∪ U = T ∪ E) :
    U = E := by
  ext j
  constructor
  · intro hj
    exact (mem_union.mp (h ▸ mem_union_right T hj : j ∈ T ∪ E)).resolve_left
      (mem_sdiff.mp (hu hj)).2
  intro hj
  exact (mem_union.mp (h.symm ▸ mem_union_right T hj : j ∈ T ∪ U)).resolve_left
    (mem_sdiff.mp (he hj)).2

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
