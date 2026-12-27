import Mettapedia.Combinatorics.WitnessRigidity.SchurNineSurvivor

/-!
# Two low-rank sides force a saturated line
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem low_partition (a : Shape A o) (b : Shape B o) (low : dim A s ≤ 2)
    (other : dim B sᶜ ≤ 2) (many : 4 ≤ directions A (s.erase o)) :
    Nine B o (sᶜ.erase o) := by
  have st : s.erase o ⊆ Ordinary o := erase_subset_erase _ (subset_univ _)
  have kill : Detect A s o := by
    by_contra no
    have d := a.on_line st (by rw [insert_erase_eq_insert,dim_eq_of_depend no]; exact low)
    omega
  have m : o ∈ sᶜ := mem_compl.mpr kill.fresh
  have sub : s ⊆ Ordinary o := (erase_eq_of_notMem kill.fresh) ▸ st
  have size := a.room _ sub kill
  have n := card_add_card_compl s
  have c := ordinary_size o
  exact ⟨b,erase_subset_erase _ (subset_univ _),
    by rw [card_erase_of_mem m]; omega,by rwa [insert_erase m]⟩

theorem Aligned.split (h : Aligned A B) (a : Shape A o) (b : Shape B o)
    (low : dim A s ≤ 2) (other : dim B sᶜ ≤ 2) :
    ∃ t, Nine A o t := by
  by_cases many : 4 ≤ directions A (s.erase o)
  · exact ⟨_,(low_partition a b low other many).transfer h.symm a⟩
  have sub : Ordinary o ⊆ (s.erase o ∪ sᶜ.erase o) := by
    intro i hi
    have ne := ordinary_iff.mp hi
    by_cases m : i ∈ s
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,m⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_compl.mpr m⟩)
  have cmp := a.seven.trans (card_le_card (image_mono (column A) sub))
  rw [image_union] at cmp
  have le : 7 ≤ directions A (s.erase o) + directions A (sᶜ.erase o) :=
    cmp.trans (card_union_le _ _)
  have d : 4 ≤ directions B (sᶜ.erase o) := by rw [← h.count]; omega
  exact ⟨_,low_partition b a other (by rwa [compl_compl]) d⟩

theorem by_support (hx : x ∈ A) (B : Code I) :
    dim (A*B) (univ.filter fun i => x i = 0) +
      dim B (univ.filter fun i => x i ≠ 0) ≤ Rank (A*B) := by
  have m : x ∈ cut A (univ.filter fun i => x i = 0) :=
    mem_cut.mpr ⟨hx,fun _ n => (mem_filter.mp n).2⟩
  exact (outside m B univ).trans (dim_le _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
