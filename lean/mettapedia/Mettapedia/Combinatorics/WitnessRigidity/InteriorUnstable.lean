import Mettapedia.Combinatorics.WitnessRigidity.InteriorCost

/-!
# A nonzero restriction cannot be stable under all other bits

Otherwise a minimum-support element would live on a single cell.
The order-two bound rules this out on every positive restriction.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem supported_on_label (pos : 0 < finrank F V)
    (closed : ∀ i ∈ Y, ∀ u ∈ V, cut F i true u ∈ V) :
    ∃ u ∈ V, ∃ x, u x ≠ 0 ∧ ∀ z, u z ≠ 0 → z ∩ Y = x ∩ Y := by
  classical
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr pos.ne')
  let S := univ.filter (fun u => u ∈ V ∧ u ≠ 0)
  obtain ⟨u,hu,mn⟩ := S.exists_min_image weight ⟨v,mem_filter.mpr ⟨mem_univ _,hv,nv⟩⟩
  obtain ⟨mem,nz⟩ := (mem_filter.mp hu).2
  obtain ⟨x,nx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨u,mem,x,nx,fun z hz => ?_⟩
  have same (i) (hi : i ∈ Y) (a b) (ha : u a ≠ 0) (hb : u b ≠ 0) (ia : i ∈ a) :
      i ∈ b := by
    by_contra v
    have d : cut F i true u ≠ 0 := fun h => ha (by simpa [cut_apply,onSide,ia] using congrFun h a)
    have j := mn _ (mem_filter.mpr ⟨mem_univ _,closed i hi u mem,d⟩)
    have k : 0 < weight (cut F i (!true) u) :=
      weight_pos.mpr ⟨b,by simpa [cut_apply,onSide,v] using hb⟩
    have := split i true u
    omega
  ext i
  simp only [mem_inter]
  exact ⟨fun h => ⟨same i h.2 z x hz nx h.1,h.2⟩,
    fun h => ⟨same i h.2 x z nx hz h.1,h.2⟩⟩

theorem unstable (p : Pivot f Y) (h : Visible f Y) (big : 4 ≤ Y.card)
    (inc : V ≤ residualSpace f Y) (hi : i ∈ Y) (pos : 0 < countAt V i)
    (closed : ∀ j ∈ Y, ∀ u ∈ V.map (cut F i true), cut F j true u ∈ V.map (cut F i true)) :
    False := by
  obtain ⟨_,⟨u,hu,rfl⟩,x,nx,fixed⟩ := supported_on_label pos closed
  have a : i ∈ x ∧ u x ≠ 0 := by simpa [cut_apply,onSide] using nx
  have iy := mem_inter.mpr ⟨a.1,hi⟩
  have ne := nonempty_iff_ne_empty.mp (show (x ∩ Y).Nonempty from ⟨i,iy⟩)
  have e : sliceAt Y (x ∩ Y) u = cut F i true u := by
    funext w
    by_cases v : w ∩ Y = x ∩ Y
    · have iw := (mem_inter.mp (v.symm ▸ iy : i ∈ w ∩ Y)).1
      simp [sliceAt,keep,cut_apply,onSide,v,iw]
    rw [show sliceAt Y (x ∩ Y) u w = 0 from keep_off (P := fun z => z ∩ Y = x ∩ Y) v]
    exact (not_ne_iff.mp (mt (fixed w) v)).symm
  have o : Vanishes (sliceAt Y (x ∩ Y) u) 2 := by
    rw [e]
    exact (order ((full f Y).order p (inc hu)) i true).mono (by omega)
  exact (h _ inter_subset_right ne).not_gt (room_order p inter_subset_right (inc hu) o
    (card_pos.mpr ⟨x,mem_cell.mpr ⟨a.2,rfl⟩⟩))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
