import MettapediaFourColor.OddAntiprismPartition

/-!
# Native sites realizing the odd antiprism partition

Three explicit end corrections and a repeated two-column fan select actual
root darts. Their centre and parity contributions are precisely the four
vertices of the geometric partition.
-/

namespace FourColor.OddAntiprism

open Equiv Equiv.Perm AntiprismDarts FanHoleSite
open Mettapedia.GraphTheory.FourColor
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def cycle (k : ℕ) : Equiv.Perm (Column k) := FiniteAntiprism.cycle (2*k)
abbrev system (k : ℕ) := FiniteAntiprism.system (2*k)

theorem cycle_value (k : ℕ) (i : Column k) : (cycle k i).val = (i.val+1) % (2*k+5) := by
  simp [cycle,FiniteAntiprism.cycle,finRotate_apply,Fin.val_add]

theorem cycle_one (k : ℕ) : cycle k (small k 1) = small k 2 := by
  apply Fin.ext
  rw [cycle_value]
  change 2 % (2*k+5) = 2
  exact Nat.mod_eq_of_lt (by omega)

theorem cycle_two (k : ℕ) : cycle k (small k 2) = small k 3 := by
  apply Fin.ext
  rw [cycle_value]
  change 3 % (2*k+5) = 3
  exact Nat.mod_eq_of_lt (by omega)

theorem cycle_last (k : ℕ) : cycle k (last k) = small k 0 := by
  apply Fin.ext
  rw [cycle_value]
  change (2*k+4+1) % (2*k+5) = 0
  simp [show 2*k+4+1 = 2*k+5 by omega]

theorem cycle_preceding (k : ℕ) (i : Fin k) : cycle k (preceding k i) = ordinary k i := by
  apply Fin.ext
  rw [cycle_value]
  change (2*i.val+4+1) % (2*k+5) = 2*i.val+5
  rw [Nat.mod_eq_of_lt (by have bound := i.isLt; omega)]

theorem cycle_small_value (k : ℕ) (i : Fin 4) :
    (cycle k (small k i)).val = i.val+1 := by
  rw [cycle_value]
  change (i.val+1) % (2*k+5) = i.val+1
  exact Nat.mod_eq_of_lt (by have bound := i.isLt; omega)

theorem cycle_ordinary_value (k : ℕ) (i : Fin k) :
    (cycle k (ordinary k i)).val = 2*i.val+6 := by
  rw [cycle_value]
  change (2*i.val+5+1) % (2*k+5) = 2*i.val+6
  rw [Nat.mod_eq_of_lt (by have bound := i.isLt; omega)]

theorem previous_ordinary (k : ℕ) (i : Fin k) :
    (cycle k).symm (ordinary k i) = preceding k i := by
  rw [Equiv.symm_apply_eq]
  exact (cycle_preceding k i).symm

def sites (k : ℕ) : Selection k → Site (system k)
  | .inl 0 => topForward (cycle k) 0 (FiniteAntiprism.no_fixed (2*k))
      (FiniteAntiprism.cyclic (2*k)) (FiniteAntiprism.no_two (2*k)) (small k 1)
  | .inl 1 => bottomForward (cycle k) 0 (FiniteAntiprism.no_fixed (2*k))
      (FiniteAntiprism.cyclic (2*k)) (FiniteAntiprism.no_two (2*k)) (small k 2)
  | .inl 2 => bottomDiagonal (cycle k) 0 (FiniteAntiprism.no_fixed (2*k))
      (FiniteAntiprism.cyclic (2*k)) (FiniteAntiprism.no_two (2*k)) (last k)
  | .inr i => topBackward (cycle k) 0 (FiniteAntiprism.no_fixed (2*k))
      (FiniteAntiprism.cyclic (2*k)) (FiniteAntiprism.no_two (2*k)) (ordinary k i)

theorem site_hub (k : ℕ) (i : Selection k) : (sites k i).hub = footprint k (i,0) := by
  rcases i with i | i
  · fin_cases i <;> rfl
  · exact topBackward_hub _ _ _ _ _ _

theorem contribution_footprint (k : ℕ) (i : Selection k) (v : Vertex (Column k)) :
    (sites k i).contribution v =
      (if footprint k (i,1) = v then 1 else 0) +
      (if footprint k (i,2) = v then 1 else 0) +
      (if footprint k (i,3) = v then 1 else 0) := by
  rcases i with i | i
  · fin_cases i
    · simp only [sites,topForward_contribution,cycle_one,footprint]
    · simp only [sites,bottomForward_contribution,cycle_two,footprint]
    · simp only [sites,bottomDiagonal_contribution,cycle_last,footprint]
  · simp only [sites,topBackward_contribution,previous_ordinary,footprint]

theorem joint_vertex_partition (k : ℕ) (v : Vertex (Column k)) :
    (∑ i : Selection k, ((if (sites k i).hub = v then 1 else 0) +
      (sites k i).contribution v)) = 1 := by
  have counts := footprint_count k v
  have four (i : Selection k) :
      (∑ j : Fin 4, if footprint k (i,j) = v then (1 : ℕ) else 0) =
        (if (sites k i).hub = v then 1 else 0) + (sites k i).contribution v := by
    rw [site_hub,contribution_footprint]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    simp [add_assoc]
  simpa only [four] using counts

end
end FourColor.OddAntiprism
