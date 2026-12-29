import MettapediaFourColor.StraightBranchAxisArm
import MettapediaFourColor.StraightBranchMixSelection

/-!
# Paying for a shared gap between two pentagons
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

/-- Two units between two fives, or opposite their common edge.
All other non-pentagonal neighbours receive one. -/
def price (t a b : Bool) : ℕ :=
  if a && b then 2 else if a || b then 1 else if t then 2 else 1

def invoiceAt (G : SimpleGraph W) [G.LocallyFinite] (p h : W) : ℕ :=
  if G.degree p = 5 ∧ G.degree h ≠ 5 then
    if Double G p h then 2 else if Bump G p h then 1 else if Triangle G p then 2 else 1
  else 0

def paidBy (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, invoiceAt G p h

/-- At each end of a shared gap we keep the triangle and the two directions.
The two faces read the same data in opposite orders. -/
structure End where
  tri : Bool
  here : Bool
  there : Bool

def End.rev (x : End) : End := ⟨x.tri, x.there, x.here⟩
def End.live (x : End) : Bool := x.here != x.tri

def End.full (x : End) : Bool := x.tri && x.here
def End.single (x : End) : Bool := x.tri && !x.here
def End.loose (x : End) : Bool := !x.tri && !x.here && x.there
def End.straight (x : End) : Bool := !x.tri && x.here && !x.there

def pair (x y : End) : Bool := x.single && y.straight || y.single && x.straight
def avoid (x y : End) : Bool :=
  x.single && y.loose || y.single && x.loose ||
    (x.full || y.full) && !(x.single || y.single)

/-- A seven can send through a gap only between two fives. When the receiving
hub is another seven or an eight, the two ends negotiate one amount. -/
def send (n : ℕ) (x y : End) : ℕ :=
  if n = 7 then (if (x.here || y.here) && !(x.tri || y.tri) then 1 else 0)
  else if n = 8 then
    if pair x y then 2 else if (x.live || y.live) && !avoid x y then 1 else 0
  else x.live.toNat + y.live.toNat

theorem swap (n : ℕ) (x y : End) : send n x y = send n y x := by
  simp only [send, pair, avoid, Bool.or_comm, Nat.add_comm]

theorem limit (n : ℕ) (x y : End) : send n x y ≤ x.live.toNat + y.live.toNat := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  by_cases h : n = 7
  · rw [h]
    exact (by decide : ∀ a b c d e f : Bool, send 7 ⟨a,b,c⟩ ⟨d,e,f⟩ ≤
      (End.mk a b c).live.toNat + (End.mk d e f).live.toNat) a b c d e f
  by_cases k : n = 8
  · rw [k]
    exact (by decide : ∀ a b c d e f : Bool, send 8 ⟨a,b,c⟩ ⟨d,e,f⟩ ≤
      (End.mk a b c).live.toNat + (End.mk d e f).live.toNat) a b c d e f
  simp [send, h, k]

def side (G : SimpleGraph W) [G.LocallyFinite] (h g p : W) : End :=
  ⟨decide (Triangle G p), decide (Bump G p h), decide (Bump G p g)⟩

def gift (G : SimpleGraph W) [G.LocallyFinite] (h g x y : W) :=
  if G.degree x = 5 ∧ G.degree y = 5 then send (G.degree g) (side G h g x) (side G h g y)
  else 0

theorem mirror_gift : gift G h g x y = gift G h g y x := by
  simp only [gift, and_comm, swap]

def parcel (G : SimpleGraph W) [G.LocallyFinite] (h g : W) : ℕ :=
  if G.degree h = 7 ∧ G.degree g ≠ 5 then
    ((Finset.range 5).filter fun n =>
      ∃ x y, G.Adj h x ∧ G.Adj g x ∧ G.Adj h y ∧ G.Adj g y ∧ x ≠ y ∧ gift G h g x y = n).sup id
  else 0


def net (G : SimpleGraph W) [G.LocallyFinite] (h p : W) : ℤ :=
  (invoiceAt G p h : ℤ) + parcel G p h - parcel G h p

def weight (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  ∑ p ∈ G.neighborFinset h, net G h p

variable [Finite W]
include geo

theorem passage (hg : G.Adj h g) (hx : G.Adj h x) (gx : G.Adj g x)
    (hy : G.Adj h y) (gy : G.Adj g y) (ne : x ≠ y) :
    parcel G h g = if G.degree h = 7 ∧ G.degree g ≠ 5 then gift G h g x y else 0 := by
  have read {z} (hz : G.Adj h z) (gz : G.Adj g z) : z = x ∨ z = y := by
    let _ := Fintype.ofFinite W
    exact two_facets geo hg hx gx hy gy ne hz gz
  unfold parcel
  split
  · apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      obtain ⟨u, v, hu, gu, hv, gv, d, rfl⟩ := (Finset.mem_filter.mp hi).2
      rcases read hu gu with rfl | rfl <;> rcases read hv gv with rfl | rfl <;>
        first | exact (d rfl).elim | exact le_rfl | exact (le_of_eq mirror_gift)
    have le : gift G h g x y ≤ 4 := by
      unfold gift
      split
      · exact (limit _ _ _).trans (by
          have a := Bool.toNat_le (side G h g x).live
          have b := Bool.toNat_le (side G h g y).live
          omega)
      decide
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le le), x, y, hx, gx, hy, gy, ne, rfl⟩)
  rfl

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
