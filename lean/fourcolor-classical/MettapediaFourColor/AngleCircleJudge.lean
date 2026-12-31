import MettapediaFourColor.AngleCircleIndex
import MettapediaFourColor.AngleCircleGoal
import MettapediaFourColor.AngleCircleAssign

/-!
# Testing the two ends of each possible join
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

noncomputable def judge := solved indexBook second proposed

noncomputable def evaluate (n : ℕ) (ps : List ℕ) :=
  (ps.flatMap (group first n)).all judge

/-- Keep the list of roots visible when assembling verified batches.
In particular, joining batches need not evaluate either one again. -/
structure Confirmed (n : ℕ) (ps : List ℕ) : Prop where
  proof : evaluate n ps

theorem merge_tests {n : ℕ} {u v : List ℕ} (a : Confirmed n u) (b : Confirmed n v) :
    Confirmed n (u ++ v) := by
  constructor
  unfold evaluate
  rw [List.flatMap_append,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨a.proof,b.proof⟩

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
