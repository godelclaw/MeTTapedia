import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceLower

/-!
# Exact classification of the endpoint and interior labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype R] [Fintype M]
    {p : SwitchMenu.Cube (L × M) (R × M)} {t : M} {n : ℕ}
variable [Nonempty L] [Nonempty R] [Nonempty M]

omit [Fintype L] [Fintype R] [Fintype M] [Nonempty L] [Nonempty R] [Nonempty M] in
theorem never_ready (t : M) : ¬ ready (∅ : Finset (L × M)) t := by
  rintro ⟨_,i,hi⟩
  exact notMem_empty _ hi

omit [Nonempty L] [Nonempty R] in
theorem bottom (w : Label L R M) :
    valid ⊥ w ↔ ∃ i, w = .inl i := by
  rcases w with i|(j|t)
  · exact iff_of_true (active_left _) ⟨i,rfl⟩
  · have hn : ¬ valid (⊥ : Pair L R M) (.inr (.inl j)) :=
      fun h => h (Classical.arbitrary M) (by simp)
    simp [hn]
  · have hn : ¬ valid (⊥ : Pair L R M) (.inr (.inr t)) :=
      fun h => never_ready t (h.1.resolve_right (not_not.mpr rfl))
    simp [hn]

omit [Nonempty L] [Nonempty R] in
theorem top (w : Label L R M) :
    valid ⊤ w ↔ ∃ j, w = .inr (.inl j) := by
  rcases w with i|(j|t)
  · have hn : ¬ valid (⊤ : Pair L R M) (.inl i) :=
      fun h => h (Classical.arbitrary M) (mem_univ _)
    simp [hn]
  · refine iff_of_true ?_ ⟨j,rfl⟩
    change missing (univ : Finset (R × M))ᶜ j
    rw [compl_univ]
    exact active_left _
  · have hn : ¬ valid (⊤ : Pair L R M) (.inr (.inr t)) := by
      intro h
      have hh : ready (univ : Finset (R × M))ᶜ t := h.2.resolve_right (not_not.mpr rfl)
      rw [compl_univ] at hh
      exact never_ready t hh
    simp [hn]

omit [Nonempty L] [Nonempty R] in
theorem interior_count :
    (interior (valid (L := L) (R := R) (M := M)) univ).card = Fintype.card M := by
  let f (t : M) : Label L R M := .inr (.inr t)
  have he : interior valid univ = univ.image f := by
    ext w
    rcases w with i|(j|t) <;> simp [interior,bottom,top,f]
  have hi : Function.Injective f :=
    fun _ _ h => Sum.inr_injective (Sum.inr_injective h)
  rw [he,card_image_of_injective _ hi,card_univ]

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
