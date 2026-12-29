import MettapediaFourColor.StraightBranchAxisLayouts

/-!
# A pair and a triple facing each other at an eight
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Axis
open Port.Height.Flood

variable [Finite W]
include geo

-- 555.55.. in cyclic order. A dot denotes any non-pentagon.
theorem threeTwo8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) = 5)
    (v6 : G.degree (r 6) ≠ 5) (v7 : G.degree (r 7) ≠ 5) :
    weight G h ≤ 8 := by
  have gap3 := eightRuns (G.degree (r 3)) (decide (Triangle G (r 2)))
    (decide (Triangle G (r 4))) (decide (Bump G (r 2) (r 3))) (decide (Bump G (r 4) (r 3)))
  dsimp only at gap3
  simp only [decide_eq_true_eq] at gap3
  rw [view8 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7,
    and_self, and_false, false_and, ↓reduceIte, stage, decide_true]
  grind only

-- 555..55. in cyclic order. A dot denotes any non-pentagon.
theorem twoThree8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) ≠ 5) (v5 : G.degree (r 5) = 5)
    (v6 : G.degree (r 6) = 5) (v7 : G.degree (r 7) ≠ 5) :
    weight G h ≤ 8 := by
  have gap7 := eightRuns (G.degree (r 7)) (decide (Triangle G (r 6)))
    (decide (Triangle G (r 0))) (decide (Bump G (r 6) (r 7))) (decide (Bump G (r 0) (r 7)))
  dsimp only at gap7
  simp only [decide_eq_true_eq] at gap7
  rw [view8 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7,
    and_self, and_false, false_and, ↓reduceIte, stage, decide_true]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
