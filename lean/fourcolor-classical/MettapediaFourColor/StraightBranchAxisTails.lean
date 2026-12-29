import MettapediaFourColor.StraightBranchAxisLayouts
import MettapediaFourColor.StraightBranchAxisReadTails

/-!
# The short pair facing four on an octagon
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
-- 5555.55. in cyclic order. A dot denotes any non-pentagon.
theorem fourTwo8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) ≠ 5) (v5 : G.degree (r 5) = 5)
    (v6 : G.degree (r 6) = 5) (v7 : G.degree (r 7) ≠ 5) :
    weight G h ≤ 8 := by
  have gap4 := eightRuns (G.degree (r 4)) (decide (Triangle G (r 3)))
    (decide (Triangle G (r 5))) (decide (Bump G (r 3) (r 4))) (decide (Bump G (r 5) (r 4)))
  dsimp only at gap4
  simp only [decide_eq_true_eq] at gap4
  have gap7 := eightRuns (G.degree (r 7)) (decide (Triangle G (r 6)))
    (decide (Triangle G (r 0))) (decide (Bump G (r 6) (r 7))) (decide (Bump G (r 0) (r 7)))
  dsimp only at gap7
  simp only [decide_eq_true_eq] at gap7
  have mark5 : Triangle G (r 5) ↔ Bump G (r 5) (r 6) :=
    (beside (reflect_geo geo) (band_small geo still.guards v5) v5
      (by omega : 6 ≤ G.degree h) ((backRow row 5).order 7) ((backRow row 5).order 0) v6 v4).1
  have mark6 : Triangle G (r 6) ↔ Bump G (r 6) (r 5) :=
    (beside geo (band_small geo still.guards v6) v6
      (by omega : 6 ≤ G.degree h) (row.order 5) (row.order 6) v5 v7).1
  have clean := blockShortTail geo dh row (Wide.sides no).1 v0 v1 v2 v3 v5 v6
  have off : ¬ Triangle G (r 5) := fun t => clean (mark5.mp t)
  have clear : ¬ Triangle G (r 6) := fun t => clean (swap_bump (mark6.mp t))
  have a (d : G.degree (r 4) = 7) : ¬ Bump G (r 3) (r 4) :=
    fun m => Wide.blockQuartet (reflect_geo geo) dh (backRow row 3)
      (Wide.sides no).2 v3 v2 v1 v0 v6 v5 ⟨d,m⟩
  have b (d : G.degree (r 4) = 7) : ¬ Bump G (r 5) (r 4) :=
    fun m => Wide.blockDuo geo dh row (Wide.sides no).1 v0 v1 v2 v3 v5 v6 ⟨d,m⟩
  have c (d : G.degree (r 7) = 7) : ¬ Bump G (r 0) (r 7) :=
    fun m => Wide.blockQuartet geo dh row (Wide.sides no).1 v0 v1 v2 v3 v5 v6 ⟨d,m⟩
  have f (d : G.degree (r 7) = 7) : ¬ Bump G (r 6) (r 7) :=
    fun m => Wide.blockDuo (reflect_geo geo) dh (backRow row 3)
      (Wide.sides no).2 v3 v2 v1 v0 v6 v5 ⟨d,m⟩
  rw [view8 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7,
    and_self, ↓reduceIte, stage, decide_true]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
