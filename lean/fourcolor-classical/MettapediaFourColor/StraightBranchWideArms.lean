import MettapediaFourColor.StraightBranchWideRim
import MettapediaFourColor.StraightBranchReadSplit
import MettapediaFourColor.StraightBranchReadSeparated
import MettapediaFourColor.StraightBranchReadNines

/-!
# One active arm per singleton controls the two narrow sizes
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

namespace Wide

theorem fine8 {r : Fin 8 → W} : fine G r =
    estimateAt G (r 7) (r 0) (r 1) +
    estimateAt G (r 0) (r 1) (r 2) +
    estimateAt G (r 1) (r 2) (r 3) +
    estimateAt G (r 2) (r 3) (r 4) +
    estimateAt G (r 3) (r 4) (r 5) +
    estimateAt G (r 4) (r 5) (r 6) +
    estimateAt G (r 5) (r 6) (r 7) +
    estimateAt G (r 6) (r 7) (r 0) := by
  rw [fine, sum8]
  rfl

theorem fine9 {r : Fin 9 → W} : fine G r =
    estimateAt G (r 8) (r 0) (r 1) +
    estimateAt G (r 0) (r 1) (r 2) +
    estimateAt G (r 1) (r 2) (r 3) +
    estimateAt G (r 2) (r 3) (r 4) +
    estimateAt G (r 3) (r 4) (r 5) +
    estimateAt G (r 4) (r 5) (r 6) +
    estimateAt G (r 5) (r 6) (r 7) +
    estimateAt G (r 6) (r 7) (r 8) +
    estimateAt G (r 7) (r 8) (r 0) := by
  rw [fine, sum9]
  rfl


theorem zero {x y : W} (off : Aim G x y → False) : pointer G x y = 0 := by
  simp [pointer, show ¬ Aim G x y from off]

theorem atMostOne {x y w z : W} (off : Aim G x y → Aim G w z → False) :
    pointer G x y + pointer G w z ≤ 2 := by
  unfold pointer
  split_ifs <;> first | decide | exact (off ‹_› ‹_›).elim

section
variable [Finite W] {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
  (no : ¬Supplies R)

include geo dh row
include no in
theorem four_two
    (a : G.degree (r 0) = 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) = 5) (d : G.degree (r 3) = 5)
    (e : G.degree (r 4) ≠ 5) (f : G.degree (r 5) = 5)
    (g : G.degree (r 6) = 5) (j : G.degree (r 7) ≠ 5) :
    fine G r ≤ 20 := by
  have lo : pointer G (r 0) (r 7) = 0 :=
    zero (blockQuartet geo dh row (sides no).1 a b c d f g)
  have hi : pointer G (r 5) (r 4) = 0 :=
    zero (blockDuo geo dh row (sides no).1 a b c d f g)
  have lo' : pointer G (r 3) (r 4) = 0 :=
    zero (blockQuartet (reflect_geo geo) dh (backRow row 3) (sides no).2 d c b a g f)
  have hi' : pointer G (r 6) (r 7) = 0 :=
    zero (blockDuo (reflect_geo geo) dh (backRow row 3) (sides no).2 d c b a g f)
  simp [fine8, estimateAt, arm, a, b, c, d, e, f, g, j]
  omega

include no in
theorem three_one_one
    (a : G.degree (r 0) = 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) = 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5)
    (g : G.degree (r 6) = 5) (j : G.degree (r 7) ≠ 5) :
    fine G r ≤ 20 + 2 * (marks G h : ℤ) := by
  have cost := charges row
  rw [sum8] at cost
  have x : pointer G (r 0) (r 7) = 0 :=
    zero (blockTrailing geo dh row (sides no).1 a b c e g)
  have y : pointer G (r 2) (r 3) ≤ 2 := bounded
  have two : pointer G (r 4) (r 3) + pointer G (r 4) (r 5) ≤ 2 + (excess G (r 4) : ℤ) :=
    single geo row dh.ge 4 e
  have six : pointer G (r 6) (r 5) + pointer G (r 6) (r 7) ≤ 2 + (excess G (r 6) : ℤ) :=
    single geo row dh.ge 6 g
  simp [fine8, estimateAt, arm, a, b, c, d, e, f, g, j]
  omega

include no in
theorem two_two_one
    (a : G.degree (r 0) = 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) ≠ 5) (d : G.degree (r 3) = 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5)
    (g : G.degree (r 6) = 5) (j : G.degree (r 7) ≠ 5) :
    fine G r ≤ 20 + 2 * (marks G h : ℤ) := by
  have cost := charges row
  rw [sum8] at cost
  have inward := atMostOne (blockInward geo dh row (sides no).1 a b d e g)
  have outward := atMostOne (blockOutward geo dh row (sides no).1 a b d e g)
  have six : pointer G (r 6) (r 5) + pointer G (r 6) (r 7) ≤ 2 + (excess G (r 6) : ℤ) :=
    single geo row dh.ge 6 g
  simp [fine8, estimateAt, arm, a, b, c, d, e, f, g, j]
  omega

theorem alternating
    (a : G.degree (r 0) = 5) (b : G.degree (r 1) ≠ 5)
    (c : G.degree (r 2) = 5) (d : G.degree (r 3) ≠ 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5)
    (g : G.degree (r 6) = 5) (j : G.degree (r 7) ≠ 5) :
    fine G r ≤ 20 + 2 * (marks G h : ℤ) := by
  have cost := charges row
  rw [sum8] at cost
  have x0 : pointer G (r 0) (r 7) + pointer G (r 0) (r 1) ≤ 2 + (excess G (r 0) : ℤ) :=
    single geo row dh.ge 0 a
  have x2 : pointer G (r 2) (r 1) + pointer G (r 2) (r 3) ≤ 2 + (excess G (r 2) : ℤ) :=
    single geo row dh.ge 2 c
  have x4 : pointer G (r 4) (r 3) + pointer G (r 4) (r 5) ≤ 2 + (excess G (r 4) : ℤ) :=
    single geo row dh.ge 4 e
  have x6 : pointer G (r 6) (r 5) + pointer G (r 6) (r 7) ≤ 2 + (excess G (r 6) : ℤ) :=
    single geo row dh.ge 6 g
  simp [fine8, estimateAt, arm, a, b, c, d, e, f, g, j]
  omega

end

variable [Finite W] {r : Fin 9 → W} (dh : G.degree h = 9) (row : RimAt R h r) (no : ¬Supplies R)
include geo dh row
include no in
theorem five_two
    (a : G.degree (r 0) = 5) (b : G.degree (r 1) = 5)
    (c : G.degree (r 2) = 5) (d : G.degree (r 3) = 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5)
    (g : G.degree (r 6) = 5) (j : G.degree (r 7) = 5)
    (k : G.degree (r 8) ≠ 5) :
    fine G r ≤ 30 := by
  have x : pointer G (r 6) (r 5) = 0 :=
    zero (blockLongPair geo dh row (sides no).1 a b c d e g j)
  have y : pointer G (r 4) (r 5) ≤ 2 := bounded
  have z : pointer G (r 0) (r 8) ≤ 2 := bounded
  have u : pointer G (r 7) (r 8) ≤ 2 := bounded
  simp [fine9, estimateAt, arm, a, b, c, d, e, f, g, j, k]
  omega

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
