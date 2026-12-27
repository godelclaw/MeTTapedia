import Mettapedia.Combinatorics.WitnessRigidity.MarkedVolumeInduction

/-!
# When the marks account for all extra leaves
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

variable [Fintype V] {X : Type} [Fintype X] {π : X → V}

noncomputable def leavesAt (π : X → V) (v : V) := (univ.filter fun i => π i = v).card

theorem leaf_sum (π : X → V) : Fintype.card X = ∑ v, leavesAt π v := by
  rw [← card_univ]
  exact card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)

omit [Fintype V] in
theorem twice (h : Marking π A) (v : V) : v ∈ A ↔ 1 < leavesAt π v := by
  rw [h.marks,leavesAt,one_lt_card]
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨i,j,a,b,c⟩ => ⟨i,a,j,b,c⟩,fun ⟨i,a,j,b,c⟩ => ⟨i,j,a,b,c⟩⟩

theorem leaf_lower (h : Marking π A) : Fintype.card V + A.card ≤ Fintype.card X := by
  have eq : Fintype.card V + A.card = ∑ v : V, (1 + if v ∈ A then 1 else 0 : ℕ) := by
    simp [sum_add_distrib]
  rw [eq,leaf_sum π]
  apply sum_le_sum
  intro v _
  by_cases m : v ∈ A
  · rw [ite_eq_left m]
    exact (twice h v).mp m
  rw [ite_eq_right m,add_zero]
  obtain ⟨i,hi⟩ := h.onto v
  exact one_le_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem double (h : Marking π (univ : Finset V)) :
    Fintype.card X = 2 * Fintype.card V ↔ ∀ v, leavesAt π v = 2 := by
  have two (v : V) (_ : v ∈ univ) : 2 ≤ leavesAt π v := (twice h v).mp (mem_univ _)
  have size : 2 * Fintype.card V = ∑ _v : V, 2 := by simp [Nat.mul_comm]
  rw [leaf_sum π,size,eq_comm,sum_eq_sum_iff_of_le two]
  simp [eq_comm]

def Stars (π : X → V) (E : V → V → Prop) :=
  (∀ i j, ¬E i j) ∧ ∀ v, leavesAt π v = 2

theorem Stars.all (g : Stars π E) (h : Marking π A) : A = univ := by
  ext i
  rw [twice h,g.2]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
