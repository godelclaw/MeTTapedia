import MettapediaFourColor.StraightBranchAxisLayouts

/-!
# Pentagons separated by wide gaps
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

-- 555.... in cyclic order. A dot denotes any non-pentagon.
theorem triple7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) ≠ 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) ≠ 5) :
    weight G h ≤ 4 + debit G h := by
  have reserve : 0 ≤ debit G h := debit_pos
  rw [view7 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6,
    and_false, false_and, ↓reduceIte]
  grind only

-- 55..5.. in cyclic order. A dot denotes any non-pentagon.
theorem apart7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) ≠ 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) ≠ 5) :
    weight G h ≤ 4 + debit G h := by
  have reserve : 0 ≤ debit G h := debit_pos
  have pay4 := feeAt_spec (G := G) (p := r 4)
  have free4 : Triangle G (r 4) ↔ Bump G (r 4) (r 3) ∧ Bump G (r 4) (r 5) :=
    two_arms geo v4 (by omega : 6 ≤ G.degree h) (row.order 3) (row.order 4) v3 v5
  rw [view7 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6,
    and_false, false_and, ↓reduceIte]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
