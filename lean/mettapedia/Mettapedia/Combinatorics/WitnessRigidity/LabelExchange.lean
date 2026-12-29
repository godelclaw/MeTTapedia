import Mettapedia.Combinatorics.WitnessRigidity.LabelMove

/-!
# A permutation carrying every lost cover to a gained cover
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {f g : Y → L} {a b : L} {u : Y}

/-- Fix the moved point and all classes outside a,b. Send the entire
smaller class b injectively to other points of a. -/
theorem redirect (hu : f u = a) (hn : a ≠ b)
    (hs : sizeOfClass f b < sizeOfClass f a) :
    ∃ π : Perm Y, (∀ y, f y ≠ a ∨ y = u →
      move f u b (π y) = swap a b (f y) ∧ f (π y) ≠ b) := by
  let A := (classOf f a).erase u
  let B := classOf f b
  let D := {y : Y // f y ≠ a ∨ y = u}
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥B ≤ Fintype.card ↥A by
      unfold A B
      unfold sizeOfClass at hs
      rw [Fintype.card_coe,Fintype.card_coe,card_erase_of_mem (mem_classOf.mpr hu)]
      omega)
  let r (z : D) : Y := if h : z.val ∈ B then (e ⟨_,h⟩).val else z.val
  have ha (z : D) (hz : z.val ∈ B) : r z ∈ A := by
    simp only [r,dite_eq_left hz]
    exact (e ⟨_,hz⟩).property
  have hd (z : D) : z.val ∉ A := by
    simp only [A,mem_erase,mem_classOf]
    exact fun ⟨hx,hy⟩ => z.property.elim (fun h => h hy) hx
  have hi : Function.Injective r := by
    intro x y he
    by_cases hx : x.val ∈ B <;> by_cases hy : y.val ∈ B
    · simp only [r,dite_eq_left hx,dite_eq_left hy] at he
      exact Subtype.ext (congrArg (fun z : ↥B => z.val) (e.injective (Subtype.ext he)))
    · exact (hd y (by simpa [r,hy] using (he ▸ ha x hx : r y ∈ A))).elim
    · exact (hd x (by simpa [r,hx] using (he.symm ▸ ha y hy : r x ∈ A))).elim
    · simp only [r,dite_eq_right hx,dite_eq_right hy] at he
      exact Subtype.ext he
  obtain ⟨π,hπ⟩ := Perm.exists_extending_pair (fun z : D => z.val) r Subtype.val_injective hi
  refine ⟨π,fun y hy => ?_⟩
  let z : D := ⟨y,hy⟩
  rw [show π y = r z from hπ z]
  by_cases hb : f y = b
  · have hh := ha z (mem_classOf.mpr hb)
    obtain ⟨hne,he⟩ := mem_erase.mp hh
    rw [stayed hne,mem_classOf.mp he,hb,swap_apply_right]
    exact ⟨rfl,hn⟩
  have he : r z = y := dite_eq_right (show z.val ∉ B from fun h => hb (mem_classOf.mp h))
  rw [he]
  by_cases h : y = u
  · rw [h,hu,moved,swap_apply_left]
    exact ⟨rfl,hn⟩
  rw [stayed h,swap_apply_of_ne_of_ne (hy.resolve_right h) hb]
  exact ⟨rfl,hb⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
