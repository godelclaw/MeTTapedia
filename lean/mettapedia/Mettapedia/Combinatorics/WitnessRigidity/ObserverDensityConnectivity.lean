import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityLaw

/-!
# Only connected supports with at least two vertices need checking
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

/-- Connectivity uses only positive edges entirely contained in the set. -/
def Linked (r : E → A → I) (w : E → ℝ) (s : Finset I) : Prop :=
  1 < s.card ∧ ∀ t ⊂ s, t.Nonempty → ∃ e, 0 < w e ∧ (∀ a, r e a ∈ s) ∧
    (∃ a, r e a ∈ t) ∧ (∃ a, r e a ∉ t)

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

omit [Fintype I] [Fintype E] [Fintype A] [Nonempty A] in
theorem Linked.vertex (h : Linked r w s) {i : I} (hi : i ∈ s) :
    ∃ e, 0 < w e ∧ (∀ a, r e a ∈ s) ∧ ∃ a, r e a = i := by
  have hh : ({i} : Finset I) ⊂ s :=
    ⟨singleton_subset_iff.mpr hi, fun hh => h.1.not_ge (by simpa using card_le_card hh)⟩
  obtain ⟨e,he,hb,⟨a,ha⟩,_⟩ := h.2 _ hh (singleton_nonempty i)
  exact ⟨e,he,hb,a,mem_singleton.mp ha⟩

omit [Fintype I] [Nonempty A] in
theorem split_le {t : Finset I} (hw : ∀ e, 0 ≤ w e)
    (h : ¬∃ e, 0 < w e ∧ (∀ a, r e a ∈ s) ∧
      (∃ a, r e a ∈ t) ∧ (∃ a, r e a ∉ t)) :
    inside r w s ≤ inside r w (s \ t) + inside r w t := by
  rw [inside,inside,inside,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hs : ∀ a, r e a ∈ s
  · by_cases ht : ∀ a, r e a ∈ t
    · simp [ht,hs]
      split <;> simp [hw]
    by_cases hz : 0 < w e
    · have ha : ∀ a, r e a ∈ s \ t := by
        intro a
        exact mem_sdiff.mpr ⟨hs a,fun he =>
          h ⟨e,hz,hs,⟨a,he⟩,not_forall.mp ht⟩⟩
      simp only [hs,ha,ht,ite_false,add_zero,le_refl]
    simp [(le_antisymm (not_lt.mp hz) (hw e))]
  simp only [hs,ite_false]
  have := hw e
  split_ifs <;> positivity

omit [Fintype I] in
theorem linked_test (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) (hε : ∀ i, 0 ≤ ε i)
    (hl : ∀ t, Linked r w t → inside r w t ≤ ∑ i ∈ t, ε i) (s : Finset I) :
    inside r w s ≤ ∑ i ∈ s, ε i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : 1 < s.card
    · by_cases hc : Linked r w s
      · exact hl s hc
      have hh := mt (And.intro hn) (show ¬Linked r w s from hc)
      push Not at hh
      obtain ⟨t,ht,htn,h⟩ := hh
      rw [← sum_sdiff ht.1]
      apply le_trans _ (add_le_add (ih _ (sdiff_ssubset ht.1 htn)) (ih t ht))
      apply split_le hw
      push Not
      exact h
    apply le_trans _ (sum_nonneg (fun i _ => hε i))
    apply sum_nonpos
    intro e _
    split
    next he =>
      by_contra! h
      obtain ⟨a⟩ := ‹Nonempty A›
      obtain ⟨b,hb⟩ := ha e h.ne' (r e a)
      exact hb (card_le_one.mp (not_lt.mp hn) _ (he b) _ (he a))
    exact le_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
