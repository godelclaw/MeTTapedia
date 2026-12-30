import Mettapedia.Combinatorics.WitnessRigidity.TriggerSmallSets

/-!
# Exact minimum filter size for each uniform target family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


variable {k : ℕ}

def sizes (S : Finset I) (V : Finset (Finset I)) :=
  {m : ℕ | ∃ F ⊆ S.powerset, possible S F V = space S V ∧ F.card = m}

theorem minimum_uniform (hk : 0 < k) (hn : k < S.card) :
    IsLeast (sizes S (S.powersetCard k)) (binomialSum (S.card - 1) (S.card - k + 1)) := by
  have hv : S.powersetCard k ⊆ S.powerset :=
    fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
  constructor
  · obtain ⟨L,hl,hc⟩ := exists_subset_card_eq (show S.card-1 ≤ S.card by omega)
    have hs : Separates (S.powersetCard k) L := by
      apply separated_by_one
      rw [card_sdiff_of_subset hl,hc]
      omega
    exact ⟨_,mandatory_in _ hl,hs.optimal hv hl,by
      rw [mandatory_level hn.le hl,initial_size,hc]⟩
  rintro _ ⟨F,hf,he,rfl⟩
  obtain ⟨L,hl,hs,ha⟩ := (interval_extremizers hf hv).mp he
  have hl' := one_omission hk hn hs
  rw [card_sdiff_of_subset hl] at hl'
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq (show S.card-1 ≤ L.card by omega)
  refine le_trans ?_ (card_le_card ha.needed)
  rw [mandatory_level hn.le hl,initial_size,← hc]
  exact binomial_mono hr _

theorem single_minimum (hn : 1 < S.card) :
    IsLeast (sizes S (S.powersetCard 1)) (2^(S.card - 1)) := by
  have he := minimum_uniform (by decide : 0 < 1) hn
  obtain ⟨L,_,hl⟩ := exists_subset_card_eq (show S.card-1 ≤ S.card by omega)
  have hc : initial L (S.card - 1 + 1) = L.powerset := by
    refine filter_true_of_mem fun D hd => ?_
    have := card_le_card (mem_powerset.mp hd)
    omega
  rwa [← hl,← initial_size,hl,hc,card_powerset,hl] at he

theorem cosingle_minimum (hn : 1 < S.card) :
    IsLeast (sizes S (S.powersetCard (S.card - 1))) S.card := by
  have he := minimum_uniform (show 0 < S.card - 1 by omega)
    (show S.card - 1 < S.card by omega)
  have hc : S.card - (S.card - 1) + 1 = 2 := by omega
  rw [hc,binomialSum,sum_range_succ,sum_range_succ] at he
  simpa only [range_zero,sum_empty,zero_add,Nat.choose_zero_right,Nat.choose_one_right,
    show 1 + (S.card - 1) = S.card by omega] using he

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
