import MettapediaFourColor.StraightBranchBill

/-!
# Opposite sides of an edge read the same directed contribution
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

/-- A single active arm pays two, discounted to one at a pure triangle.
A double pays four, halved if either end is a wing. -/
def rate (l r s t u v : Prop) : ℕ :=
  if l ∧ r then (if u ∨ v then 2 else 4)
  else if l ∨ r then (if l ∧ s ∨ r ∧ t then 1 else 2) else 0

theorem rate_swap (l r s t u v : Prop) : rate l r s t u v = rate r l t s v u := by
  simp only [rate, or_comm, and_comm]

theorem rate_max (l r s t u v : Prop) : rate l r s t u v ≤ 4 := by
  unfold rate
  split_ifs <;> decide

theorem rate_pos {l r s t u v : Prop} (on : l) : 1 ≤ rate l r s t u v := by
  unfold rate
  split_ifs <;> first | decide | tauto

theorem rate_pos' {l r s t u v : Prop} (on : l) (free : ¬ s) : 2 ≤ rate l r s t u v := by
  unfold rate
  split_ifs <;> first | decide | tauto

theorem rate_pair {l r s t u v : Prop} (a : l) (b : r) : 2 ≤ rate l r s t u v := by
  simp only [rate, a, b, and_self, ↓reduceIte]
  split <;> decide

def gift (G : SimpleGraph W) [G.LocallyFinite] (h x y : W) :=
  if G.degree x = 5 ∧ G.degree y = 5 then
    rate (Bump G x h) (Bump G y h) (Badge G x) (Badge G y) (Tag G x) (Tag G y)
  else 0

theorem mirror_gift : gift G h x y = gift G h y x := by
  simp only [gift, and_comm, rate_swap]

def post (G : SimpleGraph W) [G.LocallyFinite] (h g : W) : ℕ :=
  if G.degree h = 7 ∧ G.degree g ≠ 5 then
    ((Finset.range 5).filter fun n =>
      ∃ x y, G.Adj h x ∧ G.Adj g x ∧ G.Adj h y ∧ G.Adj g y ∧ x ≠ y ∧ gift G h x y = n).sup id
  else 0

variable [Finite W]
include geo

theorem edge_post (hg : G.Adj h g) (hx : G.Adj h x) (gx : G.Adj g x)
    (hy : G.Adj h y) (gy : G.Adj g y) (ne : x ≠ y) :
    post G h g = if G.degree h = 7 ∧ G.degree g ≠ 5 then gift G h x y else 0 := by
  have read {z} (hz : G.Adj h z) (gz : G.Adj g z) : z = x ∨ z = y := by
    let _ := Fintype.ofFinite W
    exact two_facets geo hg hx gx hy gy ne hz gz
  unfold post
  split
  · apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      obtain ⟨u, v, hu, gu, hv, gv, d, rfl⟩ := (Finset.mem_filter.mp hi).2
      rcases read hu gu with rfl | rfl <;> rcases read hv gv with rfl | rfl <;>
        first | exact (d rfl).elim | exact le_rfl | exact (le_of_eq mirror_gift)
    have le : gift G h x y ≤ 4 := by
      unfold gift
      split
      · exact rate_max _ _ _ _ _ _
      decide
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le le), x, y, hx, gx, hy, gy, ne, rfl⟩)
  rfl

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
