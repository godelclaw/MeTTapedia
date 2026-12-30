import Mettapedia.Combinatorics.WitnessRigidity.TriggerSecond

/-!
# The unique runner-up and quantitative bounds for missed labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {E : Type} [Fintype E] {r : ℕ} {a : Setting E r}
variable {F : Column E r} {P : Finset E → Prop} {e : E}


def eventTargets (E : Type) [Fintype E] (r : ℕ) (P : Finset E → Prop) :=
  (univ : Finset (Site E r)).powerset.filter (P ∘ absent)

theorem word_sub (F : Column E r) :
    setsOf F ⊆ (univ : Finset (Site E r)).powerset :=
  fun _ _ => mem_powerset.mpr (subset_univ _)

theorem event_loss (hp : Monotone P) (hn : ¬ P ∅) (F : Column E r) :
    frequency (univ : Column E r) P - frequency F P =
      shortfall univ (setsOf F) (eventTargets E r P) := by
  rw [event F hn,event univ hn,all_sets,full,shortfall,eventTargets,
    possible_eq (word_sub _) (hp.comp_antitone absent_anti),maximum_by_active]
  rfl

theorem only_top :
    (univ : Finset (Site E r)).powerset \ setsOf F = {univ} ↔ F = punctured E r := by
  have he (T : Finset (Site E r)) : bitsOf T = topWord E r ↔ T = univ := by
    have hh : bitsOf (univ : Finset (Site E r)) = topWord E r := by
      funext i
      simp [bitsOf,topWord]
    rw [← hh,bits_inj.eq_iff]
  constructor
  · intro h
    ext w
    obtain ⟨T,rfl⟩ := bits_onto w
    have hu := Finset.ext_iff.mp h T
    simp [mem_sets] at hu
    simp [punctured,he,← hu]
  rintro rfl
  ext T
  simp [mem_sets,punctured,he]

theorem second_iff (hp : Monotone P) (hn : ¬ P ∅) (hu : P univ)
    (hs : ∀ e, P (univ.erase e)) (hc : 3 ≤ Fintype.card (Site E r)) :
    frequency F P + 1 = frequency (univ : Column E r) P ↔ F = punctured E r := by
  have hv : ∅ ∈ eventTargets E r P := by simp [eventTargets,absent,hu]
  have hw (i : Site E r) (_ : i ∈ (univ : Finset (Site E r))) :
      {i} ∈ eventTargets E r P := by simp [eventTargets,absent_singleton,hs]
  rw [← only_top]
  have ha := one_short (V := eventTargets E r P) (word_sub F) (filter_subset _ _) hv hw (by simpa using hc)
  rw [← event_loss hp hn] at ha
  exact Iff.trans (by omega : _ ↔ frequency (univ : Column E r) P - frequency F P = 1)
    (ha.trans (by simp only [Finset.ext_iff,mem_sdiff]))

theorem second_threshold {g : ℕ} (hg : 0 < g) (ht : g < Fintype.card E)
    (hc : 3 ≤ Fintype.card (Site E r)) :
    frequency F (high g) + 1 = frequency (univ : Column E r) (high g) ↔
      F = punctured E r := by
  have hp : Monotone (high (E := E) g) := fun _ _ h hu => hu.trans (card_le_card h)
  refine second_iff hp (by simpa [high] using hg.ne') (by simpa [high] using ht.le) ?_ hc
  intro e
  rw [high,card_erase_of_mem (mem_univ _),card_univ]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
