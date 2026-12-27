import Mettapedia.Combinatorics.WitnessRigidity.SchurShapeSeven

/-!
# Two-dimensional restrictions and small supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Shape.on_line (h : Shape A o) (st : s ⊆ Ordinary o) (low : dim A (insert o s) ≤ 2) :
    directions A s ≤ 3 := by
  obtain ⟨v,a⟩ := h.chart
  exact a.directions_le st low

theorem Shape.capacity (h : Shape A o) (st : s ⊆ Ordinary o) (low : dim A (insert o s) ≤ 2)
    {n : ℕ} (size : ∀ i ∈ s, (Cell A i).card ≤ n) : s.card ≤ n*3 :=
  (count_cells size).trans (Nat.mul_le_mul_left _ (h.on_line st low))

theorem Shape.nine (h : Shape A o) (st : s ⊆ Ordinary o) (low : dim A (insert o s) ≤ 2) :
    s.card ≤ 9 :=
  h.capacity st low (fun _ m => h.three (st m))

theorem Shape.span (h : Shape A o) (st : s ⊆ Ordinary o) (many : 10 ≤ s.card) :
    3 ≤ dim A (insert o s) := by
  by_contra! low
  have cmp := h.nine st (by omega)
  omega

theorem Shape.retained (h : Shape A o) (st : s ⊆ Ordinary o) (loss : s.card + 10 ≤ (Ordinary o).card) :
    3 ≤ dim A sᶜ := by
  have le : insert o (Ordinary o \ s) ⊆ sᶜ := by
    refine insert_subset (mem_compl.mpr (fun k => (ordinary_iff.mp (st k)) rfl)) ?_
    exact fun _ m => mem_compl.mpr (mem_sdiff.mp m).2
  exact (h.span sdiff_subset (by rw [card_sdiff_of_subset st]; omega)).trans (dim_mono A le)

theorem Shape.no_local (h : Shape A o) (rank : Rank A = 3) (st : s ⊆ Ordinary o)
    (loss : s.card + 10 ≤ (Ordinary o).card) : delta A s = 0 := by
  have cmp := h.retained st loss
  have eq := delta_split A s
  omega

theorem Shape.line (h : Shape A o) (low : dim A s ≤ 2) :
    directions A s ≤ 4 := by
  have st : s.erase o ⊆ Ordinary o := erase_subset_erase _ (subset_univ _)
  by_cases d : Detect A s o
  · have cmp := h.room _ ((erase_eq_of_notMem d.fresh) ▸ st) d
    have le : directions A s ≤ s.card := card_image_le
    have n := h.few
    omega
  have eq : insert o (s.erase o) = insert o s := insert_erase_eq_insert
  have small := h.on_line st (by rw [eq,dim_eq_of_depend d]; exact low)
  have incl := card_le_card (image_mono (f := column A) (subset_insert o s))
  rw [← eq,image_insert] at incl
  exact incl.trans ((card_insert_le _ _).trans (Nat.add_le_add_right small 1))

theorem Shape.distance (h : Shape A o) (rk : Rank A = 3)
    (inj : Set.InjOn (column A) t) (size : 7 ≤ t.card) : Distance A t 3 := by
  rintro x hx ⟨i,_,ne⟩
  let s := t.filter (fun j => x j ≠ 0)
  have low := detect_rank (A := A) (i := i) (s := t \ s)
    ⟨x,mem_cut.mpr ⟨hx,fun j m => by_contra fun n => (mem_sdiff.mp m).2
      (mem_filter.mpr ⟨(mem_sdiff.mp m).1,n⟩)⟩,ne⟩
  have le := h.line (s := t \ s) (by omega)
  unfold directions at le
  rw [card_image_of_injOn (inj.mono (show (↑(t \ s) : Set I) ⊆ ↑t from fun _ m =>
    (mem_sdiff.mp m).1)),card_sdiff_of_subset (filter_subset _ _)] at le
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
