import MettapediaFourColor.StraightExcessRates

/-!
# Each oriented low edge pays its two endpoint demands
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

namespace Excess
open View

set_option maxRecDepth 32768
set_option Elab.async false

theorem at_five : ∀ a b c d e : Fin 3,
    let f : Index 0 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5]
    Five f → atSite f 0 ∈ localViews ∧ View.demand f ≤ total f := by decide +kernel

set_option maxHeartbeats 850000 in
-- Check the six positions with no restriction on successive high neighbours.
theorem at_six : ∀ a b c d e g : Fin 3,
    let f : Index 1 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,g.val+5]
    Six f → atSite f 0 ∈ localViews ∧ View.demand f ≤ total f := by decide +kernel

def emitting : List View := localViews.filter fun x => x.b != 7

def pairs : Bool :=
  emitting.all fun x => emitting.all fun y =>
    decide (compatible x y → give x y + give y x ≤ 0)

set_option maxHeartbeats 2000000 in
-- Check the signed sum for all compatible pairs of low vertices.
theorem low_pairs : pairs := by decide +kernel

theorem low_edge {x y : View} (hx : x ∈ localViews) (hy : y ∈ localViews)
    (edge : compatible x y) : give x y + give y x ≤ 0 := by
  have a (v : View) : v.size ≠ 7 := by unfold View.size; split <;> decide
  have l : x ∈ emitting := List.mem_filter.mpr ⟨hx,by simpa [edge.1] using a y⟩
  have r : y ∈ emitting := List.mem_filter.mpr ⟨hy,by simpa [← edge.2.1] using a x⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp low_pairs x l) y r) edge

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
