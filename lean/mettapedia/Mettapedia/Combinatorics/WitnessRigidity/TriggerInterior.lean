import Mettapedia.Combinatorics.WitnessRigidity.TriggerLocalLoss

/-!
# Charging each missing word across the entire interior
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


variable {W : Finset (Finset I)} {t : ℕ}

omit [Fintype I] in
theorem exchange (F W : Finset (Finset I)) :
    ∑ T ∈ W, (avoid F T).card = ∑ D ∈ F, (avoid W D).card := by
  simp only [avoid,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun D _ => sum_congr rfl fun T _ => by simp only [disjoint_comm]

theorem interior_bound (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (hw : W ⊆ V) (hne : ∀ T ∈ W, ∀ i ∈ S, insert i T ∈ V) :
    ∑ D ∈ S.powerset \ F, (avoid W D).card ≤ shortfall S F V := by
  rw [← exchange]
  refine le_trans ?_ (charges hf hv)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hw
    (f := charge S F V) fun _ _ _ => Nat.zero_le _)
  exact sum_le_sum fun T ht => (interior_charge (mem_powerset.mp (hv (hw ht)))
    (hne T ht) hf).ge

omit [Fintype I] in
theorem avoid_initial (S D : Finset I) (t : ℕ) :
    avoid (initial S t) D = initial (S \ D) t := by
  rw [initial,initial,avoid,filter_comm]
  change (avoid S.powerset D).filter _ = _
  rw [avoid_full]

theorem initial_bound (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (ht : initial S (t+1) ⊆ V) :
    ∑ D ∈ S.powerset \ F, binomialSum (S.card - D.card) t ≤ shortfall S F V := by
  have hw : initial S t ⊆ V := fun _ h => ht (mem_initial.mpr
    ⟨(mem_initial.mp h).1,(mem_initial.mp h).2.trans (Nat.lt_succ_self _)⟩)
  have he (T) (h : T ∈ initial S t) (i) (hi : i ∈ S) : insert i T ∈ V := by
    obtain ⟨hs,hc⟩ := mem_initial.mp h
    exact ht (mem_initial.mpr ⟨insert_subset hi hs,
      lt_of_le_of_lt (card_insert_le _ _) (Nat.succ_lt_succ hc)⟩)
  refine le_trans ?_ (interior_bound hf hv hw he)
  exact sum_le_sum fun D hd => by
    rw [avoid_initial,initial_size,card_sdiff_of_subset (mem_powerset.mp (mem_sdiff.mp hd).1)]

theorem missing_words (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (he : ∅ ∈ V) (hs : ∀ i ∈ S, {i} ∈ V) :
    (S.powerset \ F).card ≤ shortfall S F V := by
  refine le_trans ?_ (charge_le hf hv he)
  rw [interior_charge (empty_subset _) (by simpa using hs) hf]
  simp [avoid]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
