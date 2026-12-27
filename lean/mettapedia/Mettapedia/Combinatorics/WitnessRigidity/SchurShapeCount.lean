import Mettapedia.Combinatorics.WitnessRigidity.SchurLetterContraction

/-!
# Counting distinct columns and copies of a column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

abbrev directions (A : Code I) (s : Finset I) := (s.image (column A)).card

omit [Fintype I] in
theorem transversal (s : Finset I) (A : Code I) :
    ∃ t ⊆ s, Set.InjOn (column A) t ∧ t.image (column A) = s.image (column A) := by
  apply exists_subset_injOn_image_eq_of_surjOn
  intro b hb
  obtain ⟨i,m,e⟩ := mem_image.mp hb
  exact ⟨i,m,e⟩

theorem Chart.directions_le (a : Chart A o v) (st : s ⊆ Ordinary o)
    (low : dim A (insert o s) ≤ 2) : directions A s ≤ 3 := by
  obtain ⟨t,ts,inj,eq⟩ := transversal s A
  have height : Set.InjOn (fun i => (v i)⁻¹) t := by
    intro i hi j hj e
    exact inj hi hj (twin_iff.mp ((a.twin (ordinary_iff.mp (st (ts hi)))
      (ordinary_iff.mp (st (ts hj)))).mpr ⟨a.low st low (ts hi) (ts hj),e⟩))
  have cmp := a.cap (ts.trans st) (fun _ m _ n => a.low st low (ts m) (ts n))
  unfold directions
  rw [← eq,card_image_of_injOn inj]
  rwa [card_image_of_injOn height] at cmp

theorem cell_disjoint (h : ¬Twin A i j) : Disjoint (Cell A i) (Cell A j) :=
  disjoint_left.mpr fun _ m n => h ((mem_cell.mp m).trans (mem_cell.mp n).symm)

theorem cell_pos (A : Code I) (i : I) : 1 ≤ (Cell A i).card :=
  card_pos.mpr ⟨i,cell_self _ _⟩

theorem count_cells {n : ℕ} (size : ∀ i ∈ s, (Cell A i).card ≤ n) :
    s.card ≤ n * directions A s := by
  refine card_le_mul_card_image s n ?_
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  apply le_trans _ (size i hi)
  apply card_le_card
  intro j hj
  exact mem_cell.mpr (twin_iff.mpr (mem_filter.mp hj).2.symm)

theorem detect_cells (h : Detect A {i,j} o) :
    Detect A (Cell A i ∪ Cell A j) o := by
  obtain ⟨x,hx,n⟩ := h
  obtain ⟨m,z⟩ := mem_cut.mp hx
  refine ⟨x,mem_cut.mpr ⟨m,?_⟩,n⟩
  intro k hk
  rcases mem_union.mp hk with f | f
  · exact ((mem_cell.mp f).symm x m).trans (z i (by simp))
  exact ((mem_cell.mp f).symm x m).trans (z j (by simp))

theorem detect_cell (a : Letter A o) (hi : i ≠ o) : Detect A (Cell A i) o := by
  have d := (not_twin a.one).mp (fun h => a.distinct hi h.symm)
  exact (detect_cells (i := i) (j := i) (by simpa using d)).shrink subset_union_left

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
