import MettapediaFourColor.StraightBranchAxisLayouts
import MettapediaFourColor.StraightBranchAxisReadTails

/-!
# The short pair facing five on a nonagon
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

set_option maxHeartbeats 750000 in
-- 55555.55. in cyclic order. A dot denotes any non-pentagon.
theorem fiveTwo9 {r : Fin 9 → W} (dh : G.degree h = 9) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) = 5) (v7 : G.degree (r 7) = 5)
    (v8 : G.degree (r 8) ≠ 5) :
    weight G h ≤ 12 := by
  have mark6 : Triangle G (r 6) ↔ Bump G (r 6) (r 7) :=
    (beside (reflect_geo geo) (band_small geo still.guards v6) v6
      (by omega : 6 ≤ G.degree h) ((backRow row 6).order 8) ((backRow row 6).order 0) v7 v5).1
  have mark7 : Triangle G (r 7) ↔ Bump G (r 7) (r 6) :=
    (beside geo (band_small geo still.guards v7) v7
      (by omega : 6 ≤ G.degree h) (row.order 6) (row.order 7) v6 v8).1
  have clean := blockLongTail geo dh row (Wide.sides no).1 v0 v1 v2 v3 v4 v6 v7
  have stop5 (d : G.degree (r 5) = 7) : ¬ Triangle G (r 6) ∧ ¬ Bump G (r 6) (r 5) :=
    ⟨fun t => clean (mark6.mp t), fun m => Wide.blockLongPair geo dh row
      (Wide.sides no).1 v0 v1 v2 v3 v4 v6 v7 ⟨d,m⟩⟩
  have stop8 (d : G.degree (r 8) = 7) : ¬ Triangle G (r 7) ∧ ¬ Bump G (r 7) (r 8) :=
    ⟨fun t => clean (swap_bump (mark7.mp t)), fun m =>
      Wide.blockLongPair (reflect_geo geo) dh (backRow row 4)
        (Wide.sides no).2 v4 v3 v2 v1 v0 v7 v6 ⟨d,m⟩⟩
  have gap5 := nineRuns (G.degree (r 5)) (decide (Triangle G (r 6)))
    (decide (Triangle G (r 4))) (decide (Bump G (r 6) (r 5))) (decide (Bump G (r 4) (r 5)))
  dsimp only at gap5
  simp only [decide_eq_true_eq] at gap5
  specialize gap5 stop5
  rw [exchange] at gap5
  have gap8 := nineRuns (G.degree (r 8)) (decide (Triangle G (r 7)))
    (decide (Triangle G (r 0))) (decide (Bump G (r 7) (r 8))) (decide (Bump G (r 0) (r 8)))
  dsimp only at gap8
  simp only [decide_eq_true_eq] at gap8
  specialize gap8 stop8
  rw [view9 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7, v8,
    and_self, ↓reduceIte, stage, decide_true]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
