import Mettapedia.Combinatorics.WitnessRigidity.TriggerCutoff

/-!
# The first failure of additivity for arbitrary target families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


omit [Fintype I] in
theorem remnant_score (hv : V ⊆ S.powerset) (ht : T ∈ V) (hs : S ∉ V) :
    possible S (remnant S T) V = 1 + ∑ E ∈ V, (avoid (remnant S T) E).card := by
  have he : S.powerset.filter (fun E => 0 < (targets V (remnant S T) E).card) =
      insert S V := by
    ext E
    rw [mem_filter,card_pos,mem_powerset,mem_insert]
    constructor
    · rintro ⟨hu,U,hh⟩
      obtain ⟨hu',hl,hr⟩ := mem_targets.mp hh
      by_cases h : E = S
      · exact .inl h
      rw [remnant_below (Finset.ssubset_iff_subset_ne.mpr ⟨hu,h⟩)] at hl
      exact .inr ((Subset.antisymm hl hr).symm ▸ hu')
    rintro (rfl|hm)
    · exact ⟨Subset.refl _,T,mem_targets.mpr ⟨ht,
        (remnant_hits (mem_powerset.mp (hv ht))).le,mem_powerset.mp (hv ht)⟩⟩
    exact ⟨mem_powerset.mp (hv hm),_,mem_targets.mpr ⟨hm,hits_sub _ _,Subset.refl _⟩⟩
  have hu : avoid (remnant S T) S = {∅} := by
    ext D
    rw [mem_avoid,mem_singleton]
    constructor
    · intro hd
      exact eq_empty_iff_forall_notMem.mpr fun _ hi => disjoint_left.mp hd.2
        (mem_powerset.mp (remnant_in _ _ hd.1) hi) hi
    rintro rfl
    exact ⟨remnant_empty _ _,disjoint_empty_right _⟩
  rw [possible,he,sum_insert hs,hu,card_singleton]

theorem cutoff (hv : V ⊆ S.powerset) (ht : T ∈ V) (hs : S ∉ V) :
    shortfall S (remnant S T) V + 1 =
      ∑ D ∈ S.powerset \ remnant S T, (avoid V D).card := by
  rw [← exchange]
  have hf := remnant_in S T
  have := deletion_sum hf hv
  have := interval_bound hf hv
  have := remnant_score hv ht hs
  unfold shortfall
  omega

theorem deletion_radius (hv : V ⊆ S.powerset) (hs : S ∉ V) (m : ℕ) :
    (∀ F ⊆ S.powerset, (S.powerset \ F).card ≤ m →
      shortfall S F V = ∑ D ∈ S.powerset \ F, (avoid V D).card) ↔
      ∀ T ∈ V, m < (S \ T).card := by
  constructor
  · intro h T ht
    by_contra! hle
    have := h _ (remnant_in S T) (by rwa [removed_card])
    have := cutoff hv ht hs
    omega
  exact fun h F hf hm => exact_deletions hf hv fun T ht => hm.trans_lt (h T ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
