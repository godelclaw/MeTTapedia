import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftRoute

/-!
# A minimum set of positions for realizing the family of small inspections
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {W I : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
abbrev Facet (W : Type*) [Fintype W] (k : ℕ) := ↥((univ : Finset W).powersetCard k)

omit [DecidableEq W] in
theorem positions (W : Type*) [Fintype W] (k : ℕ) :
    Fintype.card (Facet W k) = (Fintype.card W).choose k := by simp [Facet]

omit [DecidableEq W] in
theorem extend (k : ℕ) (hk : k ≤ Fintype.card W) {s : Finset W} (hs : s.card ≤ k) :
    ∃ i : Facet W k, s ⊆ i.val := by
  obtain ⟨t,hst,ht,hc⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simpa using hk)
  exact ⟨⟨t,mem_powersetCard.mpr ⟨ht,hc⟩⟩,hst⟩

theorem avoids (hk : k < Fintype.card W) (a : W) :
    ∃ i : Facet W k, a ∉ i.val := by
  obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr (show k ≤ (univ.erase a).card by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  obtain ⟨h,hc⟩ := mem_powersetCard.mp hs
  exact ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,(subset_erase.mp h).2⟩

theorem missing (a : W) :
    (univ.filter (fun i : Facet W k => a ∉ i.val)).card = (Fintype.card W - 1).choose k := by
  have he : (univ.filter (fun i : Facet W k => a ∉ i.val)).image Subtype.val =
      (univ.erase a).powersetCard k := by
    ext s
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _,(mem_filter.mp hi).2⟩,
        (mem_powersetCard.mp i.property).2⟩
    intro h
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp h
    exact mem_image.mpr ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,
      mem_filter.mpr ⟨mem_univ _,(subset_erase.mp ht).2⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,he,card_powersetCard,
    card_erase_of_mem (mem_univ _),card_univ]

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
