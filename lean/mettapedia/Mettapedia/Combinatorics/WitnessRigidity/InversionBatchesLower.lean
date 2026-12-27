import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesPaths

/-!
# A forced chain of answers for every selector

The inputs are nested sets of active requests. Distinct outputs are
forced by removing all requests served by each chosen witness.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

variable {C : W → X → Prop} {s : Finset W} {H : Set X}

/-- Every selector visits strictly more outputs along some chain than
the number of witnesses needed for a minimum representative family. -/
theorem forced_chain (detect : Detects C s H)
    (bound : ∀ t ⊆ s, Represents C s t → n ≤ t.card)
    (f : Set X → Option W) (ok : ∀ d ⊆ s, Good C s (probe C s H d) (f (probe C s H d)))
    (d : Finset W) (hd : d ⊆ s) (left : (s \ d).card + k ≤ n) :
    ∃ T : Finset (Set X), (∀ U ∈ T, ∃ a ⊆ d, probe C s H a = U) ∧
      Comparable (· ⊆ ·) T ∧ k < (T.image f).card := by
  induction k generalizing d with
  | zero =>
    let U := probe C s H d
    refine ⟨{U}, fun u hu => ⟨d, Subset.refl _, (mem_singleton.mp hu).symm⟩,
      ?_, by simp⟩
    intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact .inl (Set.Subset.refl _)
  | succ k ih =>
    let U := probe C s H d
    have fail : ¬Represents C s (s \ d) :=
      fun h => by have := bound _ sdiff_subset h; omega
    obtain ⟨w, hw, out⟩ : ∃ w ∈ s, f U = some w := by
      have good := ok d hd
      change Good C s U (f U) at good
      cases eq : f U with
      | none =>
        rw [eq] at good
        obtain ⟨v, hv, x, hx, e, no⟩ := detect _ sdiff_subset fail
        refine False.elim (good ⟨v, hv, x, ⟨hx, ?_⟩, e⟩)
        intro u hu cu
        by_contra ne
        exact no u (mem_sdiff.mpr ⟨hu, ne⟩) cu
      | some w =>
        rw [eq] at good
        exact ⟨w, good.1, rfl⟩
    have sub := (erase_subset w d).trans hd
    have num : (s \ d.erase w).card + k ≤ n := by
      rw [card_sdiff_of_subset sub]
      rw [card_sdiff_of_subset hd] at left
      by_cases hw' : w ∈ d
      · rw [card_erase_of_mem hw']; omega
      · rw [erase_eq_of_notMem hw']; omega
    obtain ⟨T, mem, chain, count⟩ := ih _ sub num
    have small : ∀ V ∈ T, V ⊆ U := by
      intro V hV
      obtain ⟨a, ha, rfl⟩ := mem V hV
      exact Set.inter_subset_inter_right _ (residual_mono _ _ (ha.trans (erase_subset _ _)))
    have new : f U ∉ T.image f := by
      intro e
      obtain ⟨V, hV, same⟩ := mem_image.mp e
      obtain ⟨a, ha, rfl⟩ := mem V hV
      have good := ok a (ha.trans sub)
      rw [same, out] at good
      obtain ⟨x, hx, cx⟩ := good.2
      exact notMem_erase w d (ha (hx.2 w hw cx))
    refine ⟨insert U T, ?_, ?_, ?_⟩
    · intro V hV
      rcases mem_insert.mp hV with rfl | m
      · exact ⟨d, Subset.refl _, rfl⟩
      obtain ⟨a, ha, e⟩ := mem V m
      exact ⟨a, ha.trans (erase_subset _ _), e⟩
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | mx <;> rcases mem_insert.mp hy with rfl | my
      · exact .inl (Set.Subset.refl _)
      · exact .inr (small y my)
      · exact .inl (small x mx)
      · exact chain x mx y my
    · rw [image_insert, card_insert_of_notMem new]
      exact Nat.succ_lt_succ count

/-- Admissibility depends only on the list of batch types actually seen. -/
def Selects (C : W → X → Prop) (s : Finset W)
    (allowed : Set X → Prop) (cost : List Batch → Prop) :=
  ∃ p : Plan (fun U V : Set X => U ⊆ V) (Option W),
    ∀ U, allowed U → Good C s U (p.output U) ∧ cost (p.path U)

theorem necessary {allowed : Set X → Prop} {cost : List Batch → Prop}
    (detect : Detects C s H) (available : ∀ d ⊆ s, allowed (probe C s H d))
    (h : Selects C s allowed cost) :
    ∃ b, cost b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < budget b := by
  obtain ⟨p, ok⟩ := h
  obtain ⟨t, sub, good, best⟩ := minimum C s
  obtain ⟨T, mem, chain, count⟩ := forced_chain detect best p.output
    (fun d hd => (ok _ (available d hd)).1) s (Subset.refl _) (k := t.card) (by simp)
  have ne : T.Nonempty := by
    obtain ⟨_, h⟩ := card_pos.mp ((Nat.zero_le _).trans_lt count)
    obtain ⟨x, hx, _⟩ := mem_image.mp h
    exact ⟨x, hx⟩
  obtain ⟨U, hU, le⟩ := p.realized chain ne
  obtain ⟨d, hd, rfl⟩ := mem U hU
  exact ⟨_, (ok _ (available d hd)).2, t, sub, good, count.trans_le le⟩

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
