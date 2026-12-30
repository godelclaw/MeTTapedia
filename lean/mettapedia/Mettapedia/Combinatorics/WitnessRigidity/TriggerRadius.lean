import Mettapedia.Combinatorics.WitnessRigidity.TriggerSharpCutoff

/-!
# Sharp additivity threshold for missed-label counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {E : Type} [Fintype E] {r : ℕ} {a : Setting E r}
variable {F : Column E r} {P : Finset E → Prop} {e : E}


variable {g : ℕ}

theorem sets_onto (G : Finset (Finset (Site E r))) : ∃ F : Column E r, setsOf F = G := by
  refine ⟨G.image bitsOf,?_⟩
  ext T
  simp [mem_sets,bits_inj.eq_iff]

theorem full_absent (E : Type) [Fintype E] {r : ℕ} (hr : 0 < r) :
    absent (univ : Finset (Site E r)) = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun e he =>
    (mem_filter.mp he).2 (e,⟨0,hr⟩) (mem_univ _) rfl

theorem packed_target (ht : g ≤ Fintype.card E) (r : ℕ) :
    ∃ T ∈ eventTargets E r (high g), Fintype.card (Site E r) - T.card = g * r := by
  obtain ⟨G,_,hc⟩ := exists_subset_card_eq
    (show g ≤ (univ : Finset E).card by rwa [card_univ])
  refine ⟨Gᶜ ×ˢ (univ : Finset (Fin r)),mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),?_⟩,?_⟩
  · have hs : G ⊆ absent (Gᶜ ×ˢ (univ : Finset (Fin r))) := by
      intro e he
      refine mem_filter.mpr ⟨mem_univ _,fun j hj h => ?_⟩
      exact mem_compl.mp (mem_product.mp hj).1 (h.symm ▸ he)
    exact hc ▸ card_le_card hs
  rw [card_product,card_compl,card_univ,Fintype.card_fin,hc,
    show Fintype.card (Site E r) = Fintype.card E * r by simp [Site],Nat.sub_mul]
  have := Nat.mul_le_mul_right r ht
  omega

theorem exact_threshold_radius (hg : 0 < g) (ht : g ≤ Fintype.card E) (hr : 0 < r) (m : ℕ) :
    (∀ F : Column E r, (omissions F).card ≤ m →
      frequency (univ : Column E r) (high g) - frequency F (high g) =
        ∑ D ∈ omissions F, (avoid (eventTargets E r (high g)) D).card) ↔ m < g*r := by
  refine ⟨fun h => ?_,fun h _ hm => tail_exact hg (hm.trans_lt h)⟩
  have hp : Monotone (high (E := E) g) := fun _ _ h hu => hu.trans (card_le_card h)
  have hn : ¬ high (E := E) g ∅ := by simpa [high] using hg.ne'
  have hv : eventTargets E r (high g) ⊆ (univ : Finset (Site E r)).powerset :=
    filter_subset _ _
  have hs : univ ∉ eventTargets E r (high g) := fun h =>
    hn ((full_absent E hr) ▸ (show high g (absent (univ : Finset (Site E r))) from
      (mem_filter.mp h).2))
  obtain ⟨T,hm,he⟩ := packed_target ht r
  rw [← he,← spare]
  apply (deletion_radius hv hs m).mp _ T hm
  intro G _ hc
  obtain ⟨F,rfl⟩ := sets_onto G
  rw [← event_loss hp hn]
  exact h F hc

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
