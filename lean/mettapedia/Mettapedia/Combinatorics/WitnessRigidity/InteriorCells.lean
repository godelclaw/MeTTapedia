import Mettapedia.Combinatorics.WitnessRigidity.InteriorLabels

/-!
# Small cells and high-weight labels

The support on nonempty labels is determined by the labels with
at most two missing bits. This uses the ternary square law.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem lights_four (p : Pivot f Y) (h : Narrow f n) (e : Y.card = n+1)
    (hy : y ⊆ Y) (ne : y ≠ ∅) : (cell f Y y).card ≤ 4 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨Z,hz,eq⟩ : ∃ Z, i ∉ Z ∧ Y = insert i Z :=
    ⟨Y.erase i,notMem_erase _ _,(insert_erase (hy hi)).symm⟩
  subst Y
  rw [card_insert_of_notMem hz] at e
  have sm := h i
  rw [← Nat.succ.inj e] at sm
  refine le_trans (card_le_card ?_) ((branch_pivot p hz true).cell_below_seven_quarters sm (y.erase i))
  intro x hx
  obtain ⟨fx,w⟩ := mem_cell.mp hx
  have ix := (mem_inter.mp (w.symm ▸ hi : i ∈ x ∩ insert i Z)).1
  rw [inter_insert_of_mem ix] at w
  apply mem_cell.mpr
  rw [← w,erase_insert (by intro a; exact hz (mem_inter.mp a).2)]
  simp [cut_apply,onSide,ix,fx]

theorem room_order (p : Pivot f Y) (hy : y ⊆ Y) (hu : u ∈ residualSpace f Y)
    (o : Vanishes (sliceAt Y y u) 2) (pos : 0 < (cell u Y y).card) :
    4 < (cell f Y y).card := by
  obtain ⟨g,d,rfl⟩ := full f Y u hu
  have l := o.minimum (by rwa [slice_weight])
  rw [slice_weight] at l
  have v := o.mul_linear d.linear ∅ (by simp)
  have z : pairing f Y g g y = 0 := by
    change face (f*g*g) Y y = 0
    simpa [face,sliceAt,keep,ite_mul,sum_filter] using v
  exact lt_of_le_of_lt l (spare p hy z)

def Visible (f : Finset ι → F) (Y : Finset ι) :=
  ∀ y ⊆ Y, y ≠ ∅ → (cell f Y y).card ≤ 4

def topSet (Y : Finset ι) :=
  univ.filter (fun x : Finset ι => Y.card ≤ (x ∩ Y).card + 2)

theorem top_detects (p : Pivot f Y) (h : Visible f Y)
    (hu : u ∈ residualSpace f Y) (zero : ZeroOn (topSet Y) u) :
    outside Y u = 0 := by
  by_contra v
  obtain ⟨w,hw⟩ : ∃ w, outside Y u w ≠ 0 := by
    by_contra! no
    exact v (funext no)
  obtain ⟨a,ma,mx⟩ := exists_max_image (univ.filter fun x => u x ≠ 0)
    (fun x => (x ∩ Y).card) ⟨w,mem_filter.mpr ⟨mem_univ _,(keep_ne.mp hw).2⟩⟩
  have ha := (mem_filter.mp ma).2
  have nn : a ∩ Y ≠ ∅ := by
    have := mx w (mem_filter.mpr ⟨mem_univ _,(keep_ne.mp hw).2⟩)
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr (keep_ne.mp hw).1)
    exact card_pos.mp (by omega) |>.ne_empty
  have low : (a ∩ Y).card+2 < Y.card := by
    by_contra! bad
    exact ha (zero a (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have o := maximal_slice ((full f Y).order p hu) (inter_subset_right (s₁ := a) (s₂ := Y))
    (fun x hx => mx x (mem_filter.mpr ⟨mem_univ _,hx⟩))
  exact (h _ inter_subset_right nn).not_gt (room_order p inter_subset_right hu
    (o.mono (by omega)) (card_pos.mpr ⟨a,mem_cell.mpr ⟨ha,rfl⟩⟩))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
