import MettapediaFourColor.StraightBranchAxisLayouts
import MettapediaFourColor.StraightBranchAxisReadEnds

/-!
# A triple with two separate singletons at an eight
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

set_option maxHeartbeats 1200000 in
-- 555.5.5. in cyclic order. A dot denotes any non-pentagon.
theorem threeSingles8 {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) = 5) (v7 : G.degree (r 7) ≠ 5) :
    weight G h ≤ 8 := by
  have pay4 := feeAt_spec (G := G) (p := r 4)
  have free4 : Triangle G (r 4) ↔ Bump G (r 4) (r 3) ∧ Bump G (r 4) (r 5) :=
    two_arms geo v4 (by omega : 6 ≤ G.degree h) (row.order 3) (row.order 4) v3 v5
  have pay6 := feeAt_spec (G := G) (p := r 6)
  have free6 : Triangle G (r 6) ↔ Bump G (r 6) (r 5) ∧ Bump G (r 6) (r 7) :=
    two_arms geo v6 (by omega : 6 ≤ G.degree h) (row.order 5) (row.order 6) v5 v7
  have gap3 := eightEnd (G.degree (r 3)) (decide (Triangle G (r 2)))
    (decide (Triangle G (r 4))) (decide (Bump G (r 2) (r 3))) (decide (Bump G (r 4) (r 3)))
  dsimp only at gap3
  simp only [decide_eq_true_eq] at gap3
  specialize gap3 (fun z => (free4.mp z).1)
  have gap5 := eightFree (G.degree (r 5)) (decide (Triangle G (r 4)))
    (decide (Triangle G (r 6))) (decide (Bump G (r 4) (r 5))) (decide (Bump G (r 6) (r 5)))
  dsimp only at gap5
  simp only [decide_eq_true_eq] at gap5
  specialize gap5 (fun z => (free4.mp z).2) (fun z => (free6.mp z).1)
  have gap7 := eightEnd (G.degree (r 7)) (decide (Triangle G (r 0)))
    (decide (Triangle G (r 6))) (decide (Bump G (r 0) (r 7))) (decide (Bump G (r 6) (r 7)))
  dsimp only at gap7
  simp only [decide_eq_true_eq] at gap7
  specialize gap7 (fun z => (free6.mp z).2)
  rw [exchange] at gap7
  have mark0 : Triangle G (r 0) ↔ Bump G (r 0) (r 1) :=
    (beside (reflect_geo geo) (band_small geo still.guards v0) v0
      (by omega : 6 ≤ G.degree h) ((backRow row 0).order 7) ((backRow row 0).order 0) v1 v7).1
  have mark2 : Triangle G (r 2) ↔ Bump G (r 2) (r 1) :=
    (beside geo (band_small geo still.guards v2) v2
      (by omega : 6 ≤ G.degree h) (row.order 1) (row.order 2) v1 v3).1
  have one (left : Triangle G (r 0)) (right : Triangle G (r 2)) : False :=
    one_end geo still.guards _ (row.spoke 7) (row.edge geo.triangular 7) v7
      (row.dist.ne (by decide)) v0 v1 v2 (row.spoke 0) (row.spoke 1) (row.spoke 2)
      (row.edge geo.triangular 0) (row.edge geo.triangular 1) (row.dist.ne (by decide))
      (mark0.mp left) (swap_bump (mark2.mp right))
  have a (d : G.degree (r 3) = 7) : ¬ Bump G (r 2) (r 3) :=
    fun m => Wide.blockTrailing (reflect_geo geo) dh (backRow row 2)
      (Wide.sides no).2 v2 v1 v0 v6 v4 ⟨d,m⟩
  have b (d : G.degree (r 3) = 7) : ¬ Bump G (r 4) (r 3) :=
    blockThreeEnd geo dh row (Wide.sides no).1 v0 v1 v2 v4 v6 d
  have c (d : G.degree (r 7) = 7) : ¬ Bump G (r 0) (r 7) :=
    fun m => Wide.blockTrailing geo dh row (Wide.sides no).1 v0 v1 v2 v4 v6 ⟨d,m⟩
  have f (d : G.degree (r 7) = 7) : ¬ Bump G (r 6) (r 7) :=
    blockThreeEnd (reflect_geo geo) dh (backRow row 2) (Wide.sides no).2 v2 v1 v0 v6 v4 d
  rw [view8 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6, v7,
    and_self, ↓reduceIte, stage, decide_true, decide_false]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
