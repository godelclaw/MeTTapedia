import MettapediaFourColor.StraightBranchAxisBound

/-!
# Reading one gap in both orientations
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

/-- Net inflow at a non-pentagon flanked by two pentagons. -/
def flux (n m : ℕ) (x y : End) : ℤ :=
  (if m = 7 then (send n x.rev y.rev : ℤ) else 0) -
    (if n = 7 then (send m x y : ℤ) else 0)

theorem exchange (n m : ℕ) (x y : End) : flux n m x y = flux n m y x := by
  simp only [flux, swap]

def stage (G : SimpleGraph W) [G.LocallyFinite] (a p g : W) : End :=
  ⟨decide (Triangle G p), decide (G.degree a = 5), decide (Bump G p g)⟩

variable [Finite W]
include geo

theorem plain (dp : G.degree p = 5)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) (dh : G.degree h ≠ 5) :
    net G h p =
      (price (decide (Triangle G p)) (decide (G.degree x = 5)) (decide (G.degree y = 5)) : ℤ) := by
  rw [net, fee geo dp ph px hx py hy ne, ite_eq_right dh]
  simp [parcel, dp]

theorem vacant (dg : G.degree g ≠ 5) (hg : G.Adj h g)
    (hx : G.Adj h x) (gx : G.Adj g x) (hy : G.Adj h y) (gy : G.Adj g y)
    (ne : x ≠ y) (hole : G.degree x ≠ 5 ∨ G.degree y ≠ 5) : net G h g = 0 := by
  rw [net, passage geo hg hx gx hy gy ne, passage geo hg.symm gx hx gy hy ne]
  rcases hole with a | a <;> simp [gift, invoiceAt, dg, a]

theorem display_gap (dh : G.degree h ≠ 5) (dg : G.degree g ≠ 5)
    (dx : G.degree x = 5) (dy : G.degree y = 5)
    (hg : G.Adj h g) (hx : G.Adj h x) (gx : G.Adj g x)
    (hy : G.Adj h y) (gy : G.Adj g y) (ne : x ≠ y)
    (ha : G.Adj h a) (xa : G.Adj x a) (ag : a ≠ g)
    (hb : G.Adj h b) (yb : G.Adj y b) (bg : b ≠ g) :
    net G h g = flux (G.degree h) (G.degree g) (stage G a x g) (stage G b y g) := by
  rw [net, passage geo hg hx gx hy gy ne, passage geo hg.symm gx hx gy hy ne]
  have X := (flaps geo hx.symm xa ha gx.symm hg ag).1
  have Y := (flaps geo hy.symm yb hb gy.symm hg bg).1
  simp [gift, invoiceAt, dg, dh, dx, dy, flux, stage, side, End.rev, X, Y, Nat.cast_ite]

omit geo in
theorem single_price {t : Bool} :
    (price t false false : ℤ) = 1 + (t.toNat : ℤ) := by cases t <;> rfl

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
