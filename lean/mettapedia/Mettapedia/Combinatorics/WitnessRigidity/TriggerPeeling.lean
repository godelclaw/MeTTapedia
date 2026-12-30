import Mettapedia.Combinatorics.WitnessRigidity.TriggerExchange

/-!
# Singleton hits and the dual hypergraph of nonempty silent sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def stopped (S : Finset I) (F : Finset (Finset I)) := (silentSets S F).erase ∅

def peelable (S : Finset I) (F : Finset (Finset I)) := inside S (stopped S F)

theorem mem_stopped :
    E ∈ stopped S F ↔ E ≠ ∅ ∧ E ⊆ S ∧ hits F E = ∅ := by
  rw [stopped,mem_erase,silentSets,mem_filter,mem_powerset]

theorem fixed_iff (hf : F ⊆ S.powerset) :
    Fixed F (S \ D) ↔ hits F D = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    obtain ⟨E,he,hu⟩ := hit.mp hi
    obtain ⟨hi,hj⟩ := mem_inter.mp (hu.symm ▸ mem_singleton_self _ : i ∈ D ∩ E)
    refine (mem_sdiff.mp (h E he i hj ?_)).2 hi
    intro j h'
    obtain ⟨hj',hm⟩ := mem_erase.mp h'
    exact mem_sdiff.mpr ⟨mem_powerset.mp (hf he) hm,fun ha =>
      hj' (mem_singleton.mp (hu ▸ mem_inter.mpr ⟨ha,hm⟩))⟩
  intro h E he i hi ht
  refine mem_sdiff.mpr ⟨mem_powerset.mp (hf he) hi,fun hm => h i (hit.mpr ⟨E,he,?_⟩)⟩
  ext j
  rw [mem_inter,mem_singleton]
  constructor
  · intro hh
    by_contra hn
    exact (mem_sdiff.mp (ht (mem_erase.mpr ⟨hn,hh.2⟩))).2 hh.1
  rintro rfl
  exact ⟨hm,hi⟩

theorem stopped_in (S : Finset I) (F : Finset (Finset I)) : stopped S F ⊆ S.powerset :=
  fun _ he => mem_powerset.mpr (mem_stopped.mp he).2.1

theorem complement_fixed (hd : D ∈ F) :
    S \ D ∈ stableSets S (stopped S F) := by
  refine mem_stable.mpr ⟨sdiff_subset,(fixed_iff (D := D) (stopped_in S F)).mpr ?_⟩
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨E,he,hu⟩ := hit.mp hi
  exact notMem_empty i ((mem_stopped.mp he).2.2 ▸ hit.mpr
    ⟨D,hd,(inter_comm E D).trans hu⟩)

theorem fixed_card (hf : F ⊆ S.powerset) :
    F.card ≤ (stableSets S (stopped S F)).card := by
  refine card_le_card_of_injOn (S \ ·) (fun _ hd => complement_fixed hd) ?_
  intro A ha B hb h
  have ha := mem_powerset.mp (hf ha)
  have hb := mem_powerset.mp (hf hb)
  ext i
  have := Finset.ext_iff.mp h i
  simp only [mem_sdiff] at this
  grind

theorem peel_bound (hf : F ⊆ S.powerset) : F.card ≤ (peelable S F).card :=
  (fixed_card hf).trans (fixed_le_independent _ _ (notMem_erase _ _))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
