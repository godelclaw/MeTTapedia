import MettapediaFourColor.StraightExcessCheck
import MettapediaFourColor.StraightIsolatedOdd

/-!
# Two accounts for the complete rim
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Excess
open View

open Fin.NatCast Transfer.Alternating

variable {n : ℕ} (u : Index n → Slot)
    (mem : ∀ i, u i ∈ slots) (link : ∀ i, legal (u i) (u (i + 1)))

include mem link

/-- Each extra neighbouring high vertex saves nineteen units. -/
theorem flat_bound :
    (∑ i, weight (u i) (u (i + 1))) ≤
      19 * ((n:ℤ)+5) - 19 * (∑ i, gap (u i) : ℕ) := by
  have t := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (step (mem i) (mem (i+1)) (link i)).1)
  have r : (∑ i, level (u (i + 1))) = ∑ i, level (u i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => level (u i))
  simp only [Finset.sum_sub_distrib,r,sub_self,sub_zero,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum] at t
  simp only [Nat.cast_add,Nat.cast_ofNat] at t
  omega

/-- Start at a high neighbour. A non-pentagon changes the phase.
Returning in the other phase saves six additional units. -/
theorem phase_bound (anchor : ∃ i, u i = none) :
    (∑ i, weight (u i) (u (i + 1))) ≤
      36 * ((n:ℤ)+5) - 30 * (∑ i, nonfive (u i) : ℕ) -
      6 * (↑((∑ i, nonfive (u i) : ℕ) % 2) : ℤ) := by
  obtain ⟨k,hk⟩ := anchor
  let v : ℕ → Slot := fun j => u (k + j)
  let count (j : ℕ) := ∑ t ∈ Finset.range j, nonfive (v t)
  let score : ℕ → ℤ := fun j => peak (v j) (tick false (count j))
  have each (j : ℕ) :
      weight (v j) (v (j + 1)) - (score (j+1) - score j) ≤ 36 - 30 * (nonfive (v j) : ℤ) := by
    have ch : tick false (count (j+1)) = follows (v j) (tick false (count j)) := by
      have inc : count (j + 1) = count j + nonfive (v j) := Finset.sum_range_succ _ _
      rw [inc,nonfive,follows]
      split
      · rw [add_zero]
      exact Transfer.Alternating.next _ _
    simp only [score,ch,v,Nat.cast_add_one,← add_assoc]
    exact (step (mem _) (mem _) (link _)).2 _
  have f : count (n+5) = ∑ i, nonfive (u i) := by
    unfold count
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [v,Fin.cast_val_eq_self,Equiv.coe_addLeft] using
      Equiv.sum_comp (Equiv.addLeft k) (fun j => nonfive (u j))
  have debt : score (n + 5) - score 0 = -6 * (↑((∑ i, nonfive (u i) : ℕ) % 2) : ℤ) := by
    have ret : v (n + 5) = none := by simp [v,hk]
    have start : v 0 = none := by simp [v,hk]
    have zero : count 0 = 0 := by simp [count]
    simp only [score,ret,start,f,zero,Transfer.Alternating.tick]
    have m : (∑ i, nonfive (u i) : ℕ) % 2 = 0 ∨ (∑ i, nonfive (u i) : ℕ) % 2 = 1 := by omega
    rcases m with m|m <;> rw [m] <;> decide
  have t := Finset.sum_le_sum (s := Finset.range (n+5)) (fun j _ => each j)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub score,debt,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Nat.cast_sum,show (∑ j ∈ Finset.range (n+5), nonfive (v j)) = _
      from f] at t
  have r := Equiv.sum_comp (Equiv.addLeft k) (fun j => weight (u j) (u (j + 1)))
  simp only [Equiv.coe_addLeft,add_assoc] at r
  rw [← Fin.sum_univ_eq_sum_range] at t
  simp only [v,Nat.cast_add_one,Fin.cast_val_eq_self,r,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at t
  omega

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
