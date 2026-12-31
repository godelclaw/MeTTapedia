import MettapediaFourColor.StraightRidgeCheck
import MettapediaFourColor.StraightIsolatedOdd

/-!
# One high neighbour suffices to anchor the phase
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

namespace Ridge
open View

open Fin.NatCast Transfer.Alternating

/-- At the return to a gap the phase costs six on every odd circuit.
Even circuits always have length at least eight here. -/
theorem circuit {n : ℕ} (u : Index n → Slot)
    (mem : ∀ i, u i ∈ slots) (link : ∀ i, legal (u i) (u (i + 1)))
    (anchor : ∃ i, u i = none) (large : 7 ≤ n + 5) :
    (∑ i, weight (u i) (u (i + 1))) + 216 ≤ 36 * ((n:ℤ)+5) := by
  obtain ⟨k,hk⟩ := anchor
  let v : ℕ → Slot := fun j => u (k + j)
  let score : ℕ → ℤ := fun j => peak (tick false j) (mode (v j))
  have each (j : ℕ) :
      weight (v j) (v (j + 1)) - (score (j+1) - score j) ≤ 6 := by
    simp only [score,Transfer.Alternating.next,v,Nat.cast_add_one,← add_assoc]
    exact step (mem _) (mem _) (link _) _
  have debt : score (n + 5) - score 0 = if (n+5)%2 = 0 then 0 else -6 := by
    have ret : v (n + 5) = none := by simp [v,hk]
    have start : v 0 = none := by simp [v,hk]
    simp only [score,ret,start,Transfer.Alternating.tick]
    split <;> decide
  have t := Finset.sum_le_sum (s := Finset.range (n+5)) (fun j _ => each j)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub score,debt] at t
  have r := Equiv.sum_comp (Equiv.addLeft k) (fun j => weight (u j) (u (j + 1)))
  simp only [Equiv.coe_addLeft,add_assoc] at r
  rw [← Fin.sum_univ_eq_sum_range] at t
  simp only [v,Nat.cast_add_one,Fin.cast_val_eq_self,r,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at t
  split at t <;> omega

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
