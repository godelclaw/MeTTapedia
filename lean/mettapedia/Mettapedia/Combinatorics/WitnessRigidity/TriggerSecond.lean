import Mettapedia.Combinatorics.WitnessRigidity.TriggerDenseLoss

/-!
# The unique filter one below optimum for tests allowing every singleton
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


omit [Fintype I] in
theorem allow_small (he : ∅ ∈ V) (hs : ∀ i ∈ S, {i} ∈ V) : initial S 2 ⊆ V := by
  intro T ht
  obtain ⟨ht,hc⟩ := mem_initial.mp ht
  by_cases hn : T.card = 0
  · rwa [card_eq_zero.mp hn]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  exact hs i (singleton_subset_iff.mp ht)

theorem first_two (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (he : ∅ ∈ V) (hs : ∀ i ∈ S, {i} ∈ V)
    (hm : (S.powerset \ F).card + 1 < S.card) :
    ∑ D ∈ S.powerset \ F, (1 + (S.card - D.card)) ≤ shortfall S F V := by
  have hh (T) (ht : T ∈ initial S 2) : (S.powerset \ F).card < (S \ T).card := by
    obtain ⟨ht,hc⟩ := mem_initial.mp ht
    rw [card_sdiff_of_subset ht]
    omega
  refine le_trans ?_ (small_targets hf hv (allow_small he hs) hh)
  refine sum_le_sum fun D hd => ?_
  rw [avoid_initial,initial_size,card_sdiff_of_subset (mem_powerset.mp (mem_sdiff.mp hd).1),
    binomialSum,sum_range_succ,sum_range_succ]
  simp

theorem one_short (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset)
    (he : ∅ ∈ V) (hs : ∀ i ∈ S, {i} ∈ V) (hn : 3 ≤ S.card) :
    shortfall S F V = 1 ↔ S.powerset \ F = {S} := by
  have hm := missing_words hf hv he hs
  have hu := deletion_bound hf hv
  constructor
  · intro hd
    have hc : (S.powerset \ F).card = 1 := by
      by_contra hne
      have hh := card_eq_zero.mp (show (S.powerset \ F).card = 0 by omega)
      rw [hd,hh,sum_empty] at hu
      omega
    obtain ⟨D,hD⟩ := card_eq_one.mp hc
    have h := first_two hf hv he hs (by omega)
    rw [hD,sum_singleton,hd] at h
    have hm : D ∈ S.powerset \ F := by rw [hD]; exact mem_singleton_self _
    have ht := mem_powerset.mp (mem_sdiff.mp hm).1
    rwa [eq_of_subset_of_card_le ht (by omega)] at hD
  intro h
  have hh : avoid V S ⊆ {∅} := by
    intro D hd
    obtain ⟨ha,hb⟩ := mem_avoid.mp hd
    exact mem_singleton.mpr (eq_empty_iff_forall_notMem.mpr fun _ hi =>
      disjoint_left.mp hb (mem_powerset.mp (hv ha) hi) hi)
  have := card_le_card hh
  rw [card_singleton] at this
  rw [h,card_singleton] at hm
  rw [h,sum_singleton] at hu
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
