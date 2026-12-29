import MettapediaFourColor.StraightBranchAxisLayouts
import MettapediaFourColor.StraightBranchAxisReadEnds

/-!
# A singleton across from a run of four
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

variable [Finite W] (no : ¬Supplies R)
include geo no

set_option maxHeartbeats 500000 in
-- 5555.5.. in cyclic order. A dot denotes any non-pentagon.
theorem fourOne8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) ≠ 5) (v5 : G.degree (r 5) = 5)
    (v6 : G.degree (r 6) ≠ 5) (v7 : G.degree (r 7) ≠ 5) :
    weight G h ≤ 8 := by
  have pay5 := feeAt_spec (G := G) (p := r 5)
  have free5 : Triangle G (r 5) ↔ Bump G (r 5) (r 4) ∧ Bump G (r 5) (r 6) :=
    two_arms geo v5 (by omega : 6 ≤ G.degree h) (row.order 4) (row.order 5) v4 v6
  have gap4 := eightEnd (G.degree (r 4)) (decide (Triangle G (r 3)))
    (decide (Triangle G (r 5))) (decide (Bump G (r 3) (r 4))) (decide (Bump G (r 5) (r 4)))
  dsimp only at gap4
  simp only [decide_eq_true_eq] at gap4
  specialize gap4 (fun z => (free5.mp z).1)
  have weak (d : G.degree (r 4) = 7) : ¬ Bump G (r 5) (r 4) :=
    blockFourEnd geo dh row (Wide.sides no).1 v0 v1 v2 v3 v5 d
  rw [view8 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7,
    and_self, and_false, false_and, ↓reduceIte, stage, decide_true, decide_false]
  grind only

set_option maxHeartbeats 500000 in
-- 5555..5. in cyclic order. A dot denotes any non-pentagon.
theorem oneFour8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) ≠ 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) = 5) (v7 : G.degree (r 7) ≠ 5) :
    weight G h ≤ 8 := by
  have pay6 := feeAt_spec (G := G) (p := r 6)
  have free6 : Triangle G (r 6) ↔ Bump G (r 6) (r 5) ∧ Bump G (r 6) (r 7) :=
    two_arms geo v6 (by omega : 6 ≤ G.degree h) (row.order 5) (row.order 6) v5 v7
  have gap7 := eightEnd (G.degree (r 7)) (decide (Triangle G (r 0)))
    (decide (Triangle G (r 6))) (decide (Bump G (r 0) (r 7))) (decide (Bump G (r 6) (r 7)))
  dsimp only at gap7
  simp only [decide_eq_true_eq] at gap7
  specialize gap7 (fun z => (free6.mp z).2)
  rw [exchange] at gap7
  have weak (d : G.degree (r 7) = 7) : ¬ Bump G (r 6) (r 7) :=
    blockFourEnd (reflect_geo geo) dh (backRow row 3) (Wide.sides no).2 v3 v2 v1 v0 v6 d
  rw [view8 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7,
    and_self, and_false, false_and, ↓reduceIte, stage, decide_true, decide_false]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
