import Mettapedia.Combinatorics.WitnessRigidity.TriggerBoundary

/-!
# A separate boundary generator for each site of a shortest edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def basesOnRim (S : Finset I) (F : Finset (Finset I)) (J : Finset I) :=
  (rim S (inside S F)).filter fun Y => Y ⊆ J ∧ Spans F Y J

theorem mem_basis :
    Y ∈ basesOnRim S F J ↔ Y ∈ rim S (inside S F) ∧ Y ⊆ J ∧ Spans F Y J :=
  mem_filter

theorem witnesses_on_edge (hj : J ⊆ S) (he : E ∈ F) (hu : E ⊆ J)
    (hi : i ∈ E) (hh : Independent F (E.erase i)) :
    ∃ B ∈ basesOnRim S F J, E.erase i ⊆ B ∧ i ∉ B := by
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := extend_free hh ((erase_subset _ _).trans hu)
  have hb : B ∈ inside S F := mem_inside.mpr ⟨h₂.trans hj,h₃⟩
  refine ⟨B,mem_basis.mpr ⟨on_rim hb he (hj (hu hi)) h₁,h₂,h₄⟩,h₁,fun h => ?_⟩
  exact h₃ E he (fun j hj => by
    by_cases hji : j = i
    · exact hji.symm ▸ h
    exact h₁ (mem_erase.mpr ⟨hji,hj⟩))

theorem enough_bases (hj : J ⊆ S) (hd : ¬ Independent F J)
    {k : ℕ} (hk : ∀ E ∈ F, k ≤ E.card) : k ≤ (basesOnRim S F J).card := by
  unfold Independent at hd
  push Not at hd
  have hh : (F.filter (· ⊆ J)).Nonempty := by
    obtain ⟨E,he,hu⟩ := hd
    exact ⟨E,mem_filter.mpr ⟨he,hu⟩⟩
  obtain ⟨E,he,hmin⟩ := exists_min_image _ card hh
  obtain ⟨he,hu⟩ := mem_filter.mp he
  have ha (i) (hi : i ∈ E) : Independent F (E.erase i) := by
    intro D hm hd
    have := hmin D (mem_filter.mpr ⟨hm,hd.trans ((erase_subset _ _).trans hu)⟩)
    have := card_le_card hd
    have := card_erase_add_one hi
    omega
  choose! f hf hw using fun i hi => witnesses_on_edge hj he hu hi (ha i hi)
  refine (hk _ he).trans (card_le_card_of_injOn f (fun i hi => hf i hi) ?_)
  intro i hi j hj h
  by_contra hn
  exact (hw i hi).2 (h.symm ▸ (hw j hj).1 (mem_erase.mpr ⟨hn,hi⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
