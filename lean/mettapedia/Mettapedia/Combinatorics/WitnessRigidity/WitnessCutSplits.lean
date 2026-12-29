import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutCore

/-!
# A large cut in any family that admits binary splitting
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {G : I → I → Prop} {H : Finset (I × I)}
variable {d : Y} {k : K} {yes : K → Prop}

variable {C : Type*} {paint : I × I → C} {side : I → Bool} {s : ℕ} [Fintype I]

variable {D : Finset I → Prop}

/-- A common family of observable cuts. Children may overlap. -/
structure Splits (D : Finset I → Prop) : Prop where
  full : D univ
  split : ∀ U, D U → 1 < U.card →
    ∃ V W, D V ∧ D W ∧ V.card < U.card ∧ W.card < U.card ∧ U ⊆ V ∪ W

theorem Splits.middle (h : Splits D) {T : Finset I} (hs : 0 < s) (ht : s < T.card) :
    ∃ U, D U ∧ (U ∩ T).card ≤ s ∧ s < 2*(U ∩ T).card := by
  let L := univ.filter (fun V => D V ∧ s < (V ∩ T).card)
  have hl : univ ∈ L := mem_filter.mpr ⟨mem_univ _,h.full,by simpa using ht⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image L Finset.card ⟨_,hl⟩
  obtain ⟨hu,hh⟩ := (mem_filter.mp hu).2
  have ha := card_le_card (inter_subset_left (s₁ := U) (s₂ := T))
  obtain ⟨V,W,hv,hw,hv',hw',hsub⟩ := h.split U hu (by omega)
  have bound (X : Finset I) (hx : D X) (hc : X.card < U.card) : (X ∩ T).card ≤ s := by
    by_contra! h
    exact hc.not_ge (hmin X (mem_filter.mpr ⟨mem_univ _,hx,h⟩))
  have he : U ∩ T ⊆ V ∩ T ∪ W ∩ T := by
    intro i hi
    obtain ⟨hi,hit⟩ := mem_inter.mp hi
    rcases mem_union.mp (hsub hi) with hi|hi
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hit⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi,hit⟩)
  have := (card_le_card he).trans (card_union_le _ _)
  by_cases hv'' : s < 2*(V ∩ T).card
  · exact ⟨V,hv,bound V hv hv',hv''⟩
  exact ⟨W,hw,bound W hw hw',by omega⟩

theorem Splits.edges (h : Splits D) (hs : 0 < s) {T : Finset I}
    (ht : Expands G s 48 T) :
    ∃ U, D U ∧ 24*s < countTo G U Uᶜ := by
  obtain ⟨U,hu,hl,hh⟩ := h.middle hs ht.1
  have hx : T \ (U ∩ T) ⊆ Uᶜ := by
    intro i hi
    exact mem_compl.mpr (fun hm => (mem_sdiff.mp hi).2
      (mem_inter.mpr ⟨hm,(mem_sdiff.mp hi).1⟩))
  have := (ht.2 _ inter_subset_right hl).trans (more G inter_subset_left hx)
  exact ⟨U,hu,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
