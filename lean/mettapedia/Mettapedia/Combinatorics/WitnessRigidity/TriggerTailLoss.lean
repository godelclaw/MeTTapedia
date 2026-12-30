import Mettapedia.Combinatorics.WitnessRigidity.TriggerSecondTail

/-!
# Price of deleting words at any intermediate missed-label threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {E : Type} [Fintype E] {r : ℕ} {a : Setting E r}
variable {F : Column E r} {P : Finset E → Prop} {e : E}


variable {T : Finset (Site E r)} {g : ℕ}

theorem count_absent (T : Finset (Site E r)) :
    (absent T).card = Fintype.card E - (T.image Prod.fst).card := by
  have he : absent T = (T.image Prod.fst)ᶜ := by
    ext e
    simp [absent]
    grind
  rw [he,card_compl]

theorem allowed_initial (hg : g ≤ Fintype.card E) (r : ℕ) :
    initial univ (Fintype.card E - g + 1) ⊆ eventTargets E r (high g) := by
  intro T ht
  obtain ⟨hs,hc⟩ := mem_initial.mp ht
  refine mem_filter.mpr ⟨mem_powerset.mpr hs,?_⟩
  rw [Function.comp_apply,high,count_absent]
  have := card_image_le (s := T) (f := Prod.fst)
  omega

theorem absent_space (ht : T ∈ eventTargets E r (high g)) :
    g*r ≤ Fintype.card (Site E r) - T.card := by
  have hh : absent T ×ˢ (univ : Finset (Fin r)) ⊆ Tᶜ := by
    intro x hx
    exact mem_compl.mpr fun h =>
      (mem_filter.mp (mem_product.mp hx).1).2 x h rfl
  have he := card_le_card hh
  rw [card_product,card_univ,Fintype.card_fin,card_compl] at he
  exact le_trans (Nat.mul_le_mul_right r (show g ≤ (absent T).card from
    (mem_filter.mp ht).2)) he

def deleted {I : Type} [Fintype I] (F : Finset (Finset I)) :=
  (univ : Finset I).powerset \ F

def omissions (F : Column E r) := deleted (setsOf F)

theorem tail_charge (hg : 0 < g) (ht : g ≤ Fintype.card E) (F : Column E r) :
    (∑ D ∈ omissions F,
      binomialSum (Fintype.card (Site E r) - D.card) (Fintype.card E - g)) ≤
      frequency (univ : Column E r) (high g) - frequency F (high g) := by
  have hp : Monotone (high (E := E) g) := fun _ _ h hu => hu.trans (card_le_card h)
  rw [event_loss hp (by simpa [high] using hg.ne')]
  have he := initial_bound (V := eventTargets E r (high g))
    (word_sub F) (filter_subset _ _) (allowed_initial ht r)
  simpa only [omissions,deleted,card_univ] using he

theorem spare {I : Type} [Fintype I] (T : Finset I) :
    (univ \ T).card = Fintype.card I - T.card := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ]

theorem tail_exact (hg : 0 < g) (hm : (omissions F).card < g*r) :
    frequency (univ : Column E r) (high g) - frequency F (high g) =
      ∑ D ∈ omissions F, (avoid (eventTargets E r (high g)) D).card := by
  have hp : Monotone (high (E := E) g) := fun _ _ h hu => hu.trans (card_le_card h)
  rw [event_loss hp (by simpa [high] using hg.ne')]
  unfold omissions deleted
  apply exact_deletions (word_sub F) (show eventTargets E r (high g) ⊆ _ from filter_subset _ _)
  intro T ht
  rw [spare]
  exact hm.trans_le (absent_space ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
