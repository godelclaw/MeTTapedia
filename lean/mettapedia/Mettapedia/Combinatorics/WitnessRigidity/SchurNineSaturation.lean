import Mettapedia.Combinatorics.WitnessRigidity.SchurShapeLines

/-!
# Nine positions on a target line must form whole triples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

structure Nine (A : Code I) (o : I) (s : Finset I) : Prop extends Shape A o where
  sub : s ⊆ Ordinary o
  big : 9 ≤ s.card
  low : dim A (insert o s) ≤ 2

theorem Nine.card (n : Nine A o s) : s.card = 9 := le_antisymm (n.nine n.sub n.low) n.big

theorem Nine.total (n : Nine A o s) : (Ordinary o).card = 13 := by
  have cmp := n.capacity n.sub n.low (n := (Ordinary o).card - 10)
    (fun _ m => by have k := n.size (n.sub m); omega)
  have size := n.big
  have le := n.few
  omega

theorem Nine.whole (n : Nine A o s) (a : Chart A o v) (hi : i ∈ s) :
    group A o v i = s := by
  have le : s ⊆ group A o v i :=
    fun j hj => mem_filter.mpr ⟨n.sub hj,a.low n.sub n.low hi hj⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le le
  apply le_trans _ n.big
  apply n.nine (group_sub _ _ _ _)
  exact a.flat (group_sub _ _ _ _) fun _ m _ k =>
    (mem_filter.mp m).2.symm.trans (mem_filter.mp k).2

theorem Nine.contains (n : Nine A o s) (hi : i ∈ s) : Cell A i ⊆ s := by
  obtain ⟨v,a⟩ := n.chart
  have le := n.cell (ordinary_iff.mp (n.sub hi))
  rw [← n.whole a hi]
  intro j hj
  exact mem_filter.mpr ⟨le hj,((a.twin (ordinary_iff.mp (n.sub hi))
    (ordinary_iff.mp (le hj))).mp (mem_cell.mp hj)).1⟩

theorem directions_remove (hi : i ∈ s) (A : Code I) :
    directions A (s \ Cell A i) + 1 = directions A s := by
  have eq : (s \ Cell A i).image (column A) = (s.image (column A)).erase (column A i) := by
    ext x
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨m,r⟩ := mem_sdiff.mp hj
      exact mem_erase.mpr ⟨fun e => r (mem_cell.mpr (twin_iff.mpr e.symm)),mem_image_of_mem _ m⟩
    intro h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun e => ne (twin_iff.mp (mem_cell.mp e)).symm⟩,rfl⟩
  unfold directions
  rw [eq,card_erase_add_one (mem_image_of_mem _ hi)]

theorem Nine.triple (n : Nine A o s) (hi : i ∈ s) : (Cell A i).card = 3 := by
  have d := directions_remove hi A
  have small := n.on_line n.sub n.low
  have le := count_cells (A := A) (s := s \ Cell A i) (fun _ h => n.three (n.sub (sdiff_subset h)))
  rw [card_sdiff_of_subset (n.contains hi),n.card] at le
  have r := n.three (n.sub hi)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
