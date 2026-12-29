import MettapediaFourColor.StraightBranchAxisLayouts

/-!
# The two runs on a seven cannot each claim an extra unit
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

variable (still : Still R)
include geo still

set_option maxHeartbeats 1100000 in
-- 555.55. in cyclic order. A dot denotes any non-pentagon.
theorem twoThree7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) = 5)
    (v6 : G.degree (r 6) ≠ 5) :
    weight G h ≤ 4 + debit G h := by
  have reserve : 0 ≤ debit G h := debit_pos
  have stop3 : G.degree (r 3) = 7 →
      ¬ Bump G (r 2) (r 3) ∧ ¬ Bump G (r 4) (r 3) := by
    intro b
    have d := depart geo dh (row.add 3) still.quiet v3 v2 v4 (.inl v1)
    exact ⟨fun m => d.1 ⟨b, m⟩, fun m => d.2.1 ⟨b, m⟩⟩
  have gap3 := sevenRuns (G.degree (r 3)) (decide (Triangle G (r 2)))
    (decide (Triangle G (r 4))) (decide (Bump G (r 2) (r 3))) (decide (Bump G (r 4) (r 3)))
  dsimp only at gap3
  simp only [decide_eq_true_eq] at gap3
  specialize gap3 stop3
  have stop6 : G.degree (r 6) = 7 →
      ¬ Bump G (r 5) (r 6) ∧ ¬ Bump G (r 0) (r 6) := by
    intro b
    have d := depart geo dh (row.add 6) still.quiet v6 v5 v0 (.inl v4)
    exact ⟨fun m => d.1 ⟨b, m⟩, fun m => d.2.1 ⟨b, m⟩⟩
  have gap6 := sevenRuns (G.degree (r 6)) (decide (Triangle G (r 5)))
    (decide (Triangle G (r 0))) (decide (Bump G (r 5) (r 6))) (decide (Bump G (r 0) (r 6)))
  dsimp only at gap6
  simp only [decide_eq_true_eq] at gap6
  specialize gap6 stop6
  have mark0 : Triangle G (r 0) ↔ Bump G (r 0) (r 1) :=
    (beside (reflect_geo geo) (band_small geo still.guards v0) v0
      (by omega : 6 ≤ G.degree h) ((backRow row 0).order 6) ((backRow row 0).order 0) v1 v6).1
  have owed0 (hit : Triangle G (r 0)) : debit G h = 1 :=
    at_middle geo v5 v6 v0 v1 v2 (row.spoke 5) (row.spoke 6) (row.spoke 0)
      (row.spoke 1) (row.spoke 2) (row.edge geo.triangular 5) (row.edge geo.triangular 6)
      (row.edge geo.triangular 0) (row.edge geo.triangular 1) (row.dist.ne (by decide))
      (row.dist.ne (by decide)) (row.dist.ne (by decide)) (mark0.mp hit)
  have mark2 : Triangle G (r 2) ↔ Bump G (r 2) (r 1) :=
    (beside geo (band_small geo still.guards v2) v2
      (by omega : 6 ≤ G.degree h) (row.order 1) (row.order 2) v1 v3).1
  have owed2 (hit : Triangle G (r 2)) : debit G h = 1 :=
    at_middle geo v4 v3 v2 v1 v0 (row.spoke 4) (row.spoke 3) (row.spoke 2)
      (row.spoke 1) (row.spoke 0) (row.edge geo.triangular 3).symm (row.edge geo.triangular 2).symm
      (row.edge geo.triangular 1).symm (row.edge geo.triangular 0).symm (row.dist.ne (by decide))
      (row.dist.ne (by decide)) (row.dist.ne (by decide)) (mark2.mp hit)
  have one (left : Triangle G (r 0)) (right : Triangle G (r 2)) : False :=
    one_end geo still.guards _ (row.spoke 6) (row.edge geo.triangular 6) v6
      (row.dist.ne (by decide)) v0 v1 v2 (row.spoke 0) (row.spoke 1) (row.spoke 2)
      (row.edge geo.triangular 0) (row.edge geo.triangular 1) (row.dist.ne (by decide))
      (mark0.mp left) (swap_bump (mark2.mp right))
  have mark4 : Triangle G (r 4) ↔ Bump G (r 4) (r 5) :=
    (beside (reflect_geo geo) (band_small geo still.guards v4) v4
      (by omega : 6 ≤ G.degree h) ((backRow row 4).order 6) ((backRow row 4).order 0) v5 v3).1
  have mark5 : Triangle G (r 5) ↔ Bump G (r 5) (r 4) :=
    (beside geo (band_small geo still.guards v5) v5
      (by omega : 6 ≤ G.degree h) (row.order 4) (row.order 5) v4 v6).1
  have clean (s : Bump G (r 4) (r 5)) : False :=
    still.closed ⟨h, .inr (.inr (.inr (.inr (tripod geo dh row v0 v1 v2 v4 v5 s))))⟩
  have off : ¬ Triangle G (r 4) := fun t => clean (mark4.mp t)
  have clear : ¬ Triangle G (r 5) := fun t => clean (swap_bump (mark5.mp t))
  rw [view7 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6,
    and_self, ↓reduceIte, stage, decide_true]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
