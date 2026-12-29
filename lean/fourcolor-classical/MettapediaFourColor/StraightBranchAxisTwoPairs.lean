import MettapediaFourColor.StraightBranchAxisLayouts
import MettapediaFourColor.StraightBranchAxisReadProngs

/-!
# The two pairs facing each other at an eight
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

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Axis
open Port.Height.Flood

variable (still : Still R) (no : ¬Supplies R)
include geo still no

set_option maxHeartbeats 1300000 in
-- 55.55.5. in cyclic order. A dot denotes any non-pentagon.
theorem pairs8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) ≠ 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) = 5) (v7 : G.degree (r 7) ≠ 5) :
    weight G h ≤ 8 := by
  have pay6 := feeAt_spec (G := G) (p := r 6)
  have free6 : Triangle G (r 6) ↔ Bump G (r 6) (r 5) ∧ Bump G (r 6) (r 7) :=
    two_arms geo v6 (by omega : 6 ≤ G.degree h) (row.order 5) (row.order 6) v5 v7
  have gap2 := eightRuns (G.degree (r 2)) (decide (Triangle G (r 1)))
    (decide (Triangle G (r 3))) (decide (Bump G (r 1) (r 2))) (decide (Bump G (r 3) (r 2)))
  dsimp only at gap2
  simp only [decide_eq_true_eq] at gap2
  have gap5 := eightEnd (G.degree (r 5)) (decide (Triangle G (r 4)))
    (decide (Triangle G (r 6))) (decide (Bump G (r 4) (r 5))) (decide (Bump G (r 6) (r 5)))
  dsimp only at gap5
  simp only [decide_eq_true_eq] at gap5
  specialize gap5 (fun z => (free6.mp z).1)
  have gap7 := eightEnd (G.degree (r 7)) (decide (Triangle G (r 0)))
    (decide (Triangle G (r 6))) (decide (Bump G (r 0) (r 7))) (decide (Bump G (r 6) (r 7)))
  dsimp only at gap7
  simp only [decide_eq_true_eq] at gap7
  specialize gap7 (fun z => (free6.mp z).2)
  rw [exchange] at gap7
  have mark0 : Triangle G (r 0) ↔ Bump G (r 0) (r 1) :=
    (beside (reflect_geo geo) (band_small geo still.guards v0) v0
      (by omega : 6 ≤ G.degree h) ((backRow row 0).order 7) ((backRow row 0).order 0) v1 v7).1
  have mark1 : Triangle G (r 1) ↔ Bump G (r 1) (r 0) :=
    (beside geo (band_small geo still.guards v1) v1
      (by omega : 6 ≤ G.degree h) (row.order 0) (row.order 1) v0 v2).1
  have mark3 : Triangle G (r 3) ↔ Bump G (r 3) (r 4) :=
    (beside (reflect_geo geo) (band_small geo still.guards v3) v3
      (by omega : 6 ≤ G.degree h) ((backRow row 3).order 7) ((backRow row 3).order 0) v4 v2).1
  have mark4 : Triangle G (r 4) ↔ Bump G (r 4) (r 3) :=
    (beside geo (band_small geo still.guards v4) v4
      (by omega : 6 ≤ G.degree h) (row.order 3) (row.order 4) v3 v5).1
  have first : Triangle G (r 0) ↔ Triangle G (r 1) :=
    ⟨fun t => mark1.mpr (swap_bump (mark0.mp t)), fun t => mark0.mpr (swap_bump (mark1.mp t))⟩
  have second : Triangle G (r 4) ↔ Triangle G (r 3) :=
    ⟨fun t => mark3.mpr (swap_bump (mark4.mp t)), fun t => mark4.mpr (swap_bump (mark3.mp t))⟩
  have left (t : Triangle G (r 0)) (d : G.degree (r 5) = 7) :
      ¬ Bump G (r 4) (r 5) ∧ ¬ Bump G (r 6) (r 5) :=
    ⟨blockInnerProng geo dh row (Wide.sides no).1 v0 v1 v3 v4 v6 d (mark0.mp t),
      blockOuterProng geo dh row (Wide.sides no).1 v0 v1 v3 v4 v6 d (mark0.mp t)⟩
  have right (t : Triangle G (r 4)) (d : G.degree (r 7) = 7) :
      ¬ Bump G (r 0) (r 7) ∧ ¬ Bump G (r 6) (r 7) :=
    ⟨blockInnerProng (reflect_geo geo) dh (backRow row 4)
       (Wide.sides no).2 v4 v3 v1 v0 v6 d (mark4.mp t),
      blockOuterProng (reflect_geo geo) dh (backRow row 4)
       (Wide.sides no).2 v4 v3 v1 v0 v6 d (mark4.mp t)⟩
  rw [view8 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7,
    and_self, ↓reduceIte, stage, decide_true, decide_false]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
