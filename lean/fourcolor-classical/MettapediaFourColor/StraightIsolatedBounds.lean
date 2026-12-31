import MettapediaFourColor.StraightIsolatedOdd
import MettapediaFourColor.StraightIsolatedForbid

/-!
# Counting coherent visits on an actual short rim
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace Transfer

theorem seven_walk (u : Index 2 → View)
    (mem : ∀ i, u i ∈ View.states) (travel : ∀ i, View.Link (u i) (u (i + 1)))
    (none : crowded (ring u) = false) :
    (∑ i, View.bill (u i) (u (i + 1))) + 216 ≤ 36 * ((2:ℤ)+5) := by
  have large (i : Index 2) : digit (u i).size = 1 := by
    have e := Finset.single_le_sum (f := fun j => if ring u j then 0 else (1:ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [crowded,decide_eq_false_iff_not] at none
    by_cases q : (u i).size = 5
    · rw [show ring u i = false by simp [ring,q]] at e
      simp only [Bool.false_eq_true,↓reduceIte] at e
      exact (none (by omega)).elim
    simp [digit,q]
  have same (i : Index 2) : tag (u i) = 7 := by
    have l := (travel (i-1)).2.1
    rw [sub_add_cancel] at l
    rw [tag,← l,(travel i).1,large,large,large]
  have t := Alternating.circuit u
    (fun i => (charges (mem i) (mem _) (travel i)).2 (same i) (same _))
    same (by decide) (by decide)
  omega

variable {n : ℕ}

theorem branch {ban : Pattern n → Bool}
    (pass : survey ban (fun a => wide.closes (triple (n + 5) a) (n + 5)))
    (lo : 7 ≤ n + 5) (hi : n + 5 ≤ 12)
    (u : Index n → View) (mem : ∀ i, u i ∈ View.states)
    (travel : ∀ i, View.Link (u i) (u (i + 1)))
    (reject : ∀ j, ban (ring (offset u j)) = false) :
    (∑ i, View.bill (u i) (u (i + 1))) + 216 ≤ 36 * ((n:ℤ)+5) := by
  exact surveyed pass (fun v me tr =>
    close_ring wide v (fun i => (charges (me i) (me _) (tr i)).1)
      tr _ (decode (ring v)) lo hi) u mem travel reject

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
