import Mettapedia.Combinatorics.WitnessRigidity.LabelReserve

/-!
# A sharp binary example and the role of the order of choices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Y K L : Type*}

theorem obstruction [Fintype L] {f : Y → L} {S : K → Finset Y} {d : Y}
    (h : Complete f S d) {k : K} (hd : d ∈ S k) :
    Fintype.card L < (S k).card := by
  have he : univ ⊆ ((S k).erase d).image f := by
    intro a _
    obtain ⟨y,hy,hne,ha⟩ := h k hd a
    exact mem_image.mpr ⟨y,mem_erase.mpr ⟨hne,hy⟩,ha⟩
  have hb := (card_le_card he).trans card_image_le
  rw [card_univ,card_erase_of_mem hd] at hb
  have hp := card_pos.mpr (show (S k).Nonempty from ⟨_,hd⟩)
  omega

variable [Fintype K] [Fintype L]

omit [Fintype K] in
/-- At the binary boundary 2K, take K disjoint pairs covering the domain.
Even a completely arbitrary labeling cannot rescue a single deletion. -/
theorem partition_obstruction (e : K × L ≃ Y) :
    ∃ S : K → Finset Y, ∀ (f : Y → L) d, ¬ Complete f S d := by
  refine ⟨fun k => univ.image (fun a : L => e (k,a)),?_⟩
  intro f d h
  obtain ⟨⟨k,a⟩,rfl⟩ := e.surjective d
  have hlt := obstruction h (k := k) (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  exact (not_lt_of_ge (card_image_le.trans (card_univ.le))) hlt

theorem binary_boundary [Fintype Y] (he : Fintype.card Y = Fintype.card K * 2) :
    ∃ S : K → Finset Y, ∀ (f : Y → Bool) d, ¬ Complete f S d := by
  apply partition_obstruction (Fintype.equivOfCardEq _)
  rw [Fintype.card_prod,Fintype.card_bool,he]

omit [Fintype K] in
/-- Allowing the list to see the deletion defeats the covering conclusion. -/
theorem revealed [Nonempty L] (d : Y) (f : Y → L) :
    ¬ Complete f (fun _ : Unit => {d}) d := by
  intro h
  have := obstruction h (k := ()) (mem_singleton_self d)
  simp at this

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
