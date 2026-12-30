import Mettapedia.Combinatorics.WitnessRigidity.TriggerLevelTest

/-!
# Counting the necessary words on a uniform layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def initial (S : Finset I) (r : ℕ) := S.powerset.filter fun T => T.card < r

def binomialSum (n r : ℕ) := ∑ j ∈ range r, n.choose j

theorem mem_initial {r : ℕ} : T ∈ initial S r ↔ T ⊆ S ∧ T.card < r := by
  rw [initial,mem_filter,mem_powerset]

theorem initial_size (S : Finset I) (r : ℕ) : (initial S r).card = binomialSum S.card r := by
  have hh : ∀ T ∈ initial S r, T.card ∈ range r := fun _ h => mem_range.mpr (mem_initial.mp h).2
  rw [card_eq_sum_card_fiberwise (f := card) hh]
  refine sum_congr rfl fun j hj => ?_
  have he : (initial S r).filter (fun T => T.card = j) = S.powersetCard j := by
    ext T
    simp only [mem_filter,mem_initial,mem_powersetCard]
    have := mem_range.mp hj
    grind
  rw [he,card_powersetCard]

theorem initial_sub (ht : T ⊆ S) (r : ℕ) : initial T r ⊆ initial S r :=
  filter_subset_filter _ fun _ he => mem_powerset.mpr ((mem_powerset.mp he).trans ht)

theorem binomial_mono (ht : T ⊆ S) (r : ℕ) : binomialSum T.card r ≤ binomialSum S.card r := by
  rw [← initial_size,← initial_size]
  exact card_le_card (initial_sub ht r)

theorem mandatory_level {k : ℕ} (hn : k ≤ S.card) (hl : L ⊆ S) :
    mandatory (S.powersetCard k) L = initial L (S.card - k + 1) := by
  ext D
  rw [mem_mandatory,mem_initial]
  apply and_congr_right
  intro hd
  have he := card_sdiff_of_subset (hd.trans hl)
  have := card_le_card (hd.trans hl)
  constructor
  · rintro ⟨T,ht,h⟩
    obtain ⟨ht,hk⟩ := mem_powersetCard.mp ht
    have hu : T ⊆ S \ D := fun _ hi => mem_sdiff.mpr ⟨ht hi,disjoint_left.mp h hi⟩
    have := card_le_card hu
    omega
  intro hc
  obtain ⟨T,ht,hk⟩ := exists_subset_card_eq (show k ≤ (S \ D).card by omega)
  exact ⟨_,mem_powersetCard.mpr ⟨ht.trans sdiff_subset,hk⟩,
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp (ht hi)).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
