import Mettapedia.Combinatorics.WitnessRigidity.TriggerNeighborhood

/-!
# Simultaneously charging the unoccupied part of each target
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def charge (S : Finset I) (F V : Finset (Finset I)) (T : Finset I) :=
  2^(S \ T).card - incoming (ceiling S V T) F T

def shortfall (S : Finset I) (F V : Finset (Finset I)) :=
  space S V - possible S F V

theorem charges (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    ∑ T ∈ V, charge S F V T ≤ shortfall S F V := by
  have he : (∑ T ∈ V, charge S F V T) + (∑ T ∈ V, incoming (ceiling S V T) F T) =
      space S V := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T ht => Nat.sub_add_cancel ?_
    exact (incoming_mono (ceiling_sub _ _ _) _ _).trans
      (capacity_bound hf (mem_powerset.mp (hv ht)))
  have := ceiling_cover S F V
  unfold shortfall
  omega

theorem charge_le (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) (ht : T ∈ V) :
    charge S F V T ≤ shortfall S F V :=
  (single_le_sum (f := charge S F V) (fun _ _ => Nat.zero_le _) ht).trans (charges hf hv)

omit [Fintype I] in
theorem at_self (F : Finset (Finset I)) (T : Finset I) :
    incoming T F T = (avoid F T).card := by
  have he : T.powerset.filter (fun E => CanSend F E T) = {T} := by
    ext E
    rw [mem_filter,mem_powerset,mem_singleton]
    exact ⟨fun h => Subset.antisymm h.1 h.2.2,by
      rintro rfl
      exact ⟨Subset.refl _,hits_sub _ _,Subset.refl _⟩⟩
  rw [incoming,he,sum_singleton]

omit [Fintype I] in
theorem all_neighbors (ht : T ⊆ S) (h : ∀ i ∈ S, insert i T ∈ V) :
    ceiling S V T = T :=
  Subset.antisymm (fun _ hi => (mem_ceiling.mp hi).2.resolve_right
    (not_not.mpr (h _ (mem_ceiling.mp hi).1))) (under_ceiling ht _)

omit [Fintype I] in
theorem interior_charge (ht : T ⊆ S) (h : ∀ i ∈ S, insert i T ∈ V) (hf : F ⊆ S.powerset) :
    charge S F V T = (avoid (S.powerset \ F) T).card := by
  have he : avoid (S.powerset \ F) T = (S \ T).powerset \ avoid F T := by
    rw [← avoid_full]
    ext E
    simp only [mem_sdiff,mem_avoid]
    tauto
  rw [charge,all_neighbors ht h,at_self,he]
  rw [card_sdiff_of_subset (avoid_in hf _),card_powerset]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
