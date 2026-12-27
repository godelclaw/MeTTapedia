import Mettapedia.Combinatorics.WitnessRigidity.SchurNineAlignment

/-!
# Choose two triples and two outsiders while protecting prescribed sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem left_over {s t : Finset I} (lt : t.card < s.card) : ∃ i ∈ s, i ∉ t := by
  by_contra! h
  exact lt.not_ge (card_le_card h)

theorem Nine.avoid (n : Nine A o s) (hk : k ∈ Ordinary o) :
    ∃ i ∈ s, ∃ j ∈ s, Disjoint (Cell A i) (Cell A j) ∧ k ∉ Cell A i ∧ k ∉ Cell A j := by
  have m := n.three hk
  obtain ⟨i,hi,ni⟩ := left_over (s := s) (t := Cell A k) (by rw [n.card]; omega)
  have size := card_union_le (Cell A k) (Cell A i)
  rw [n.triple hi] at size
  obtain ⟨j,hj,nj⟩ := left_over (s := s) (t := Cell A k ∪ Cell A i) (by rw [n.card]; omega)
  refine ⟨i,hi,j,hj,cell_disjoint (fun e => nj (mem_union_right _ (mem_cell.mpr e))),?_,?_⟩
  · exact fun h => ni (mem_cell.mpr (mem_cell.mp h).symm)
  exact fun h => nj (mem_union_left _ (mem_cell.mpr (mem_cell.mp h).symm))

theorem Nine.outside (n : Nine A o s) : (Ordinary o \ s).card = 4 := by
  rw [card_sdiff_of_subset n.sub,n.total,n.card]

theorem Nine.others (n : Nine A o s) (k l : I) :
    ∃ i ∈ Ordinary o \ s, ∃ j ∈ Ordinary o \ s,
      i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
  have size := n.outside
  have two : ({k,l} : Finset I).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨i,hi,ni⟩ := left_over (s := Ordinary o \ s) (t := {k,l}) (by omega)
  have three := card_insert_le i ({k,l} : Finset I)
  obtain ⟨j,hj,nj⟩ := left_over (s := Ordinary o \ s) (t := {i,k,l}) (by omega)
  simp only [mem_insert,mem_singleton,not_or] at ni nj
  exact ⟨i,hi,j,hj,Ne.symm nj.1,Ne.symm ni.1,Ne.symm nj.2.1,Ne.symm ni.2,Ne.symm nj.2.2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
