import Mettapedia.Combinatorics.WitnessRigidity.TriggerUniformMinimum

/-!
# The load on targets admitting no one-site extension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def ceiling (S : Finset I) (V : Finset (Finset I)) (T : Finset I) :=
  S.filter fun i => i ∈ T ∨ insert i T ∉ V

theorem mem_ceiling : i ∈ ceiling S V T ↔ i ∈ S ∧ (i ∈ T ∨ insert i T ∉ V) :=
  mem_filter

theorem under_ceiling (ht : T ⊆ S) (V : Finset (Finset I)) :
    T ⊆ ceiling S V T :=
  fun _ hi => mem_ceiling.mpr ⟨ht hi,.inl hi⟩

theorem ceiling_sub (S : Finset I) (V : Finset (Finset I)) (T : Finset I) :
    ceiling S V T ⊆ S := filter_subset _ _

theorem reaches_ceiling (he : E ⊆ S) (h : 0 < (targets V F E).card) :
    ∃ T ∈ V, E ⊆ ceiling S V T ∧ CanSend F E T := by
  obtain ⟨T,ht,hh⟩ := exists_max_image _ card (card_pos.mp h)
  obtain ⟨hm,hc⟩ := mem_filter.mp ht
  refine ⟨T,hm,?_,hc⟩
  intro i hi
  refine mem_ceiling.mpr ⟨he hi,or_iff_not_imp_left.mpr fun hn hu => ?_⟩
  have := hh (insert i T) (mem_targets.mpr
    ⟨hu,hc.1.trans (subset_insert _ _),insert_subset hi hc.2⟩)
  rw [card_insert_of_notMem hn] at this
  omega

theorem incoming_mono (hu : U ⊆ S) (F : Finset (Finset I)) (T : Finset I) :
    incoming U F T ≤ incoming S F T :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ fun _ he =>
    mem_powerset.mpr ((mem_powerset.mp he).trans hu)) (fun _ _ _ => Nat.zero_le _)

theorem incoming_as (hu : U ⊆ S) (F : Finset (Finset I)) (T : Finset I) :
    incoming U F T = ∑ E ∈ S.powerset,
      if E ⊆ U ∧ CanSend F E T then (avoid F E).card else 0 := by
  rw [← sum_filter,incoming]
  refine sum_congr ?_ fun _ _ => rfl
  ext E
  simp only [mem_filter,mem_powerset]
  exact ⟨fun h => ⟨h.1.trans hu,h⟩,And.right⟩

theorem ceiling_cover (S : Finset I) (F V : Finset (Finset I)) :
    possible S F V ≤ ∑ T ∈ V, incoming (ceiling S V T) F T := by
  rw [possible,sum_filter]
  simp_rw [incoming_as (ceiling_sub S V _) F]
  rw [sum_comm]
  refine sum_le_sum fun E he => ?_
  split
  next h =>
    obtain ⟨T,ht,hc⟩ := reaches_ceiling (mem_powerset.mp he) h
    exact le_trans (le_of_eq (ite_eq_left hc).symm)
      (single_le_sum (f := fun T => if E ⊆ ceiling S V T ∧ CanSend F E T then
        (avoid F E).card else 0) (fun _ _ => Nat.zero_le _) ht)
  next => exact Nat.zero_le _

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
