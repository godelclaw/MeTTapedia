import MettapediaFourColor.StraightBranchLimit
import MettapediaFourColor.StraightBranchBonuses

/-!
# Direct contributions along runs of fives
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

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

include geo dh row
omit [Fintype W] in
theorem first5 [Finite W] (l : G.degree (r 6) ≠ 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) = 5) : net G h (r 0) = 3 := by
  rw [on_five geo dh row m]
  simp [arm, l, n]

omit [Fintype W] in
theorem last5 [Finite W] (l : G.degree (r 6) = 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) ≠ 5) : net G h (r 0) = 3 := by
  rw [on_five geo dh row m]
  simp [arm, l, n]

omit [Fintype W] in
theorem between5 [Finite W] (l : G.degree (r 6) = 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) = 5) : net G h (r 0) = 4 := by
  rw [on_five geo dh row m]
  simp [arm, l, n]

omit [Fintype W] in
theorem alone5 [Finite W] (l : G.degree (r 6) ≠ 5) (m : G.degree (r 0) = 5)
    (n : G.degree (r 1) ≠ 5) :
    net G h (r 0) = 2 + (bonus G (r 0) : ℤ) := by
  rw [on_five geo dh row m]
  simp [arm, l, n]

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
