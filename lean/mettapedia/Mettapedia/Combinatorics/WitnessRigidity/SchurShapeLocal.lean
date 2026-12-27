import Mettapedia.Combinatorics.WitnessRigidity.SchurShapeCount

/-!
# One target line cannot accommodate an entire short relation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

structure Shape (A : Code I) (o : I) : Prop extends Letter A o where
  few : (Ordinary o).card ≤ 13
  room : ∀ s ⊆ Ordinary o, Detect A s o → 9 + s.card ≤ (Ordinary o).card

theorem ordinary_all (o : I) : insert o (Ordinary o) = univ := insert_erase (mem_univ _)

theorem ordinary_size (o : I) : (Ordinary o).card + 1 = Fintype.card I := by
  rw [← card_univ,← ordinary_all o,card_insert_of_notMem (by simp)]

theorem Shape.raw (h : Shape A o) (hi : i ∈ Ordinary o) :
    9 + (Cell A i).card ≤ (Ordinary o).card :=
  h.room _ (h.cell (ordinary_iff.mp hi)) (detect_cell h.toLetter (ordinary_iff.mp hi))

theorem Shape.large (h : Shape A o) : 9 ≤ (Ordinary o).card := by
  simpa only [card_empty,add_zero] using h.room _ (empty_subset _) (full_detect h.full o)

theorem Shape.rank (h : Shape A o) : 3 ≤ Rank A := by
  by_contra! low
  obtain ⟨v,a⟩ := h.chart
  have cmp := a.directions_le (s := Ordinary o) Subset.rfl (by
    rw [ordinary_all,dim_univ]; omega)
  have size := h.large
  have many := count_cells (A := A) (s := Ordinary o) (n := (Ordinary o).card - 9)
    (fun i hi => by have k := h.raw hi; omega)
  have le := many.trans (Nat.mul_le_mul_left _ cmp)
  have n := h.few
  omega

theorem Shape.out (h : Shape A o) (a : Chart A o v) (i : I) :
    ∃ j ∈ Ordinary o, tag A o v i ≠ tag A o v j := by
  by_contra! fix
  have low := a.flat (s := Ordinary o) Subset.rfl
    (fun k hk j hj => (fix k hk).symm.trans (fix j hj))
  rw [ordinary_all,dim_univ] at low
  exact Nat.not_lt_of_ge low h.rank

theorem Shape.joint (h : Shape A o) (a : Chart A o v) (hi : i ∈ Ordinary o)
    (hj : j ∈ Ordinary o) (diff : tag A o v i ≠ tag A o v j) :
    9 + ((Cell A i).card + (Cell A j).card) ≤ (Ordinary o).card := by
  have io := ordinary_iff.mp hi
  have jo := ordinary_iff.mp hj
  have le := h.room _ (union_subset (h.cell io) (h.cell jo))
    (detect_cells (a.cross io jo diff))
  rw [card_union_of_disjoint (cell_disjoint (fun e => diff ((a.twin io jo).mp e).1))] at le
  exact le

theorem Shape.size (h : Shape A o) (hi : i ∈ Ordinary o) :
    10 + (Cell A i).card ≤ (Ordinary o).card := by
  obtain ⟨v,a⟩ := h.chart
  obtain ⟨j,hj,diff⟩ := h.out a i
  have le := h.joint a hi hj diff
  have lo := cell_pos A j
  omega

theorem Shape.bounds (h : Shape A o) : 11 ≤ (Ordinary o).card ∧ (Ordinary o).card ≤ 13 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (Ordinary o).card from lt_of_lt_of_le (by decide) h.large)
  have le := h.size hi
  have lo := cell_pos A i
  exact ⟨by omega,h.few⟩

theorem Shape.three (h : Shape A o) (hi : i ∈ Ordinary o) : (Cell A i).card ≤ 3 := by
  have le := h.size hi
  have n := h.few
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
