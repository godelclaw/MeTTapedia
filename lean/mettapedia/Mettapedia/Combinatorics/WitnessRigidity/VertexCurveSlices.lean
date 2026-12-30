import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveMerge

/-!
# The interior of an arbitrary cube family in two slices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)}


def interior (S : Finset I) (F : Finset (Finset I)) := F \ rim S F

theorem mem_interior :
    E ∈ interior S F ↔ E ∈ F ∧ ∀ j ∈ S, insert j E ∈ F ∧ E.erase j ∈ F := by
  rw [interior,mem_sdiff,mem_rim]
  simp only [not_and_or,not_exists,not_or,not_not]
  grind

theorem interior_split (F : Finset (Finset I)) (S : Finset I) :
    (interior S F).card + (rim S F).card = F.card :=
  card_sdiff_add_card_eq_card (rim_in _ _)

theorem slice_sizes (F : Finset (Finset I)) (i : I) :
    (front F i).card + (back F i).card = F.card := by
  rw [front,back,card_image_iff.mpr,add_comm]
  · exact card_filter_add_card_filter_not _
  intro E he T ht h
  have hh := congrArg (insert i) h
  simp only [insert_erase (mem_filter.mp he).2,insert_erase (mem_filter.mp ht).2] at hh
  exact hh

theorem lower_slice (hi : i ∉ S) :
    front (interior (insert i S) F) i ⊆ interior S (front F i) ∩ back F i := by
  intro E he
  obtain ⟨he,h⟩ := mem_front.mp he
  obtain ⟨hf,hh⟩ := mem_interior.mp he
  exact mem_inter.mpr ⟨mem_interior.mpr ⟨mem_front.mpr ⟨hf,h⟩,fun j hj => by
    have hu := hh j (mem_insert_of_mem hj)
    have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
    exact ⟨mem_front.mpr ⟨hu.1,by simp [hne,h]⟩,mem_front.mpr ⟨hu.2,
      fun ha => h (mem_erase.mp ha).2⟩⟩⟩,mem_back.mpr ⟨(hh i (mem_insert_self _ _)).1,h⟩⟩

theorem upper_slice (hi : i ∉ S) :
    back (interior (insert i S) F) i ⊆ interior S (back F i) ∩ front F i := by
  intro E he
  obtain ⟨he,h⟩ := mem_back.mp he
  obtain ⟨hf,hh⟩ := mem_interior.mp he
  have he' := (hh i (mem_insert_self _ _)).2
  rw [erase_insert h] at he'
  refine mem_inter.mpr ⟨mem_interior.mpr ⟨mem_back.mpr ⟨hf,h⟩,?_⟩,mem_front.mpr ⟨he',h⟩⟩
  intro j hj
  obtain ⟨ha,hb⟩ := hh j (mem_insert_of_mem hj)
  have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
  rw [insert_comm] at ha
  have heq : (insert i E).erase j = insert i (E.erase j) := by
    ext k
    simp only [mem_erase,mem_insert]
    grind
  rw [heq] at hb
  exact ⟨mem_back.mpr ⟨ha,by simp [hne,h]⟩,mem_back.mpr
    ⟨hb,fun hu => h (mem_erase.mp hu).2⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
