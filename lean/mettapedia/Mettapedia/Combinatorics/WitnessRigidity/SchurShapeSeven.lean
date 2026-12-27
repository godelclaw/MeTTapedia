import Mettapedia.Combinatorics.WitnessRigidity.SchurShapeLocal

/-!
# At least seven ordinary directions are necessary in each factor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def group (A : Code I) (o : I) (v : I → ℚ) (i : I) :=
  (Ordinary o).filter (fun j => tag A o v i = tag A o v j)

theorem group_sub (A : Code I) (o : I) (v : I → ℚ) (i : I) :
    group A o v i ⊆ Ordinary o := filter_subset _ _

theorem Chart.group_small (a : Chart A o v) (i : I) :
    directions A (group A o v i) ≤ 3 := by
  apply a.directions_le (group_sub _ _ _ _)
  apply a.flat (group_sub _ _ _ _)
  intro j hj k hk
  exact (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2

theorem Chart.group_split (a : Chart A o v) (i : I) :
    directions A (Ordinary o) =
      directions A (group A o v i) + directions A (Ordinary o \ group A o v i) := by
  let g := group A o v i
  have d : Disjoint (g.image (column A)) ((Ordinary o \ g).image (column A)) := by
    apply disjoint_left.mpr
    intro x h k
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨l,hl,e⟩ := mem_image.mp k
    obtain ⟨jo,eq⟩ := mem_filter.mp hj
    obtain ⟨lo,n⟩ := mem_sdiff.mp hl
    have same := ((a.twin (ordinary_iff.mp jo) (ordinary_iff.mp lo)).mp (twin_iff.mpr e.symm)).1
    exact n (mem_filter.mpr ⟨lo,eq.trans same⟩)
  unfold directions
  rw [← card_union_of_disjoint d,← image_union,union_sdiff_of_subset (group_sub _ _ _ _)]

theorem Shape.singles (h : Shape A o) (a : Chart A o v) (hi : i ∈ Ordinary o)
    (sat : (Ordinary o).card ≤ 10 + (Cell A i).card) (hj : j ∈ Ordinary o \ group A o v i) :
    (Cell A j).card ≤ 1 := by
  obtain ⟨m,n⟩ := mem_sdiff.mp hj
  have k := h.joint a hi m (fun e => n (mem_filter.mpr ⟨m,e⟩))
  omega

theorem Shape.seven (h : Shape A o) : 7 ≤ directions A (Ordinary o) := by
  by_contra! low
  obtain ⟨h₁,h₂⟩ := h.bounds
  by_cases sat : ∃ i ∈ Ordinary o, (Ordinary o).card ≤ 10 + (Cell A i).card
  · obtain ⟨i,m,e⟩ := sat
    obtain ⟨v,a⟩ := h.chart
    have cmp := count_cells (A := A) (s := Ordinary o \ group A o v i)
      (fun _ hj => h.singles a m e hj)
    rw [card_sdiff_of_subset (group_sub _ _ _ _),one_mul] at cmp
    have big := count_cells (A := A) (n := (Ordinary o).card - 10) (s := group A o v i)
      (fun _ hj => by have k := h.size (group_sub _ _ _ _ hj); omega)
    rw [a.group_split i] at low
    have small := a.group_small i
    rcases (by omega : (Ordinary o).card = 11 ∨ (Ordinary o).card = 12 ∨
      (Ordinary o).card = 13) with q | q | q <;> rw [q] at big <;> simp only [Nat.reduceSub] at big <;> omega
  push Not at sat
  have cmp := count_cells (A := A) (s := Ordinary o) (n := (Ordinary o).card - 11)
    (fun i hi => by have k := sat i hi; omega)
  have le := cmp.trans (Nat.mul_le_mul_left _ (show directions A (Ordinary o) ≤ 6 by omega))
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
