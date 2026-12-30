import Mettapedia.Combinatorics.WitnessRigidity.TriggerCapacity

/-!
# Sharp cover threshold for distinct observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Y O K : Type} {q t : ℕ} {S T : Finset Y}
variable {P : Finset Y → Prop}

theorem image_capacity_iff {p : Y → O} :
    ResistantSet (SmallImage p t) q S ↔ q*t < (S.image p).card := by
  refine ⟨fun h => ?_,image_capacity⟩
  by_contra! hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(S.image p) ≤ Fintype.card (Fin q × Fin t) by simpa)
  let B (i : Fin q) := ((S.image p).attach.filter fun a => (e a).1 = i)
  let F (i : Fin q) := S.filter fun y => p y ∈ (B i).image Subtype.val
  have he (i : Fin q) : SmallImage p t (F i) := by
    refine (card_le_card (show (F i).image p ⊆ (B i).image Subtype.val from ?_)).trans
      (card_image_le.trans ?_)
    · exact image_subset_iff.mpr fun y hy => (mem_filter.mp hy).2
    have hu : Set.InjOn (fun a => (e a).2) (B i) := by
      intro a ha b hb hab
      exact e.injective (Prod.ext (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm) hab)
    rw [← card_image_iff.mpr hu]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  apply h (univ.image F) (card_image_le.trans (card_univ.trans_le (Fintype.card_fin _).le))
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact he i
  intro y hy
  let a : ↥(S.image p) := ⟨_,mem_image_of_mem p hy⟩
  let i := (e a).1
  refine mem_biUnion.mpr ⟨F i,mem_image_of_mem _ (mem_univ i),?_⟩
  exact mem_filter.mpr ⟨hy,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩⟩

theorem count_capacity_iff :
    ResistantSet (fun U => U.card ≤ t) q S ↔ q*t < S.card := by
  have he : SmallImage (id : Y → Y) t = (fun U => U.card ≤ t) := by
    funext U
    simp [SmallImage]
  rw [← he,image_capacity_iff,image_id]

theorem ResistantSet.weaken {R : Finset Y → Prop} (h : ResistantSet P q S)
    (hR : ∀ U, R U → P U) : ResistantSet R q S :=
  fun C hc hU => h C hc (fun U hu => hR _ (hU U hu))

theorem ResistantSet.localize (h : ResistantSet P q S)
    {R : Finset Y → Prop} (hR : ∀ U ⊆ S, R U → P U) (hr : Antitone R) :
    ResistantSet R q S := by
  apply (escape_iff hr).mp
  intro K _ hk F
  obtain ⟨z,hz,he⟩ := h.escape K hk F
  exact ⟨z,hz,fun k hu h' => he k hu (hR _ inter_subset_left h')⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
