import MettapediaFourColor.StraightBranchWide

/-!
# How much an octagon or a larger vertex can receive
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

/-- Use the same base tariff at non-pentagons omitted from the original bill. -/
def supplement (G : SimpleGraph W) [G.LocallyFinite] (p h : W) : ℕ :=
  if G.degree p = 5 ∧ G.degree h ≠ 5 ∧ G.degree h ≠ 7 then
    if Double G p h then 4 else if Bump G p h then 3 else 2
  else 0

def receipt (G : SimpleGraph W) [G.LocallyFinite] (h p : W) : ℤ :=
  net G h p + supplement G p h

def total (G : SimpleGraph W) [G.LocallyFinite] (h : W) : ℤ :=
  ∑ p ∈ G.neighborFinset h, receipt G h p

def pointer (G : SimpleGraph W) [G.LocallyFinite] (p g : W) : ℤ :=
  if Aim G p g then 2 else 0

def estimateAt (G : SimpleGraph W) [G.LocallyFinite] (x p y : W) : ℤ :=
  if G.degree p = 5 then 2 + arm G x + (arm G y : ℤ)
  else if G.degree x = 5 ∧ G.degree y = 5 then pointer G x p + pointer G y p else 0

def ceilingAt (a b c : Bool) : ℤ :=
  if b then 2 + (if a then 1 else 0) + (if c then 1 else 0)
  else if a && c then 4 else 0

theorem bounded : pointer G x p ≤ 2 := by unfold pointer; split <;> decide

theorem relax : estimateAt G x p y ≤
    ceilingAt (decide (G.degree x = 5)) (decide (G.degree p = 5)) (decide (G.degree y = 5)) := by
  have a : pointer G x p ≤ 2 := bounded
  have b : pointer G y p ≤ 2 := bounded
  by_cases dx : G.degree x = 5 <;> by_cases dp : G.degree p = 5 <;> by_cases dy : G.degree y = 5 <;>
    simp [estimateAt, ceilingAt, arm, dx, dp, dy]
  omega

theorem twice : (parcel G p x y : ℤ) ≤ pointer G x p + pointer G y p := by
  unfold parcel pointer rate
  split_ifs <;> first | decide | omega | tauto

variable [Finite W]
include geo

theorem supplement_cost (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) (dp : G.degree p = 5)
    (nh : G.degree h ≠ 5) (off : G.degree h ≠ 7) :
    supplement G p h = 2 + arm G x + arm G y := by
  obtain ⟨one, two⟩ := flaps geo ph px hx py hy ne
  by_cases dx : G.degree x = 5 <;> by_cases dy : G.degree y = 5 <;>
    simp [supplement, dp, nh, off, one, two, arm, dx, dy]

theorem high (hp : G.Adj h p) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) (dh : 8 ≤ G.degree h) :
    receipt G h p ≤ estimateAt G x p y := by
  have nh : G.degree h ≠ 5 := by omega
  have off : G.degree h ≠ 7 := by omega
  by_cases dp : G.degree p = 5
  · rw [receipt, net_basic dp, supplement_cost geo hp.symm px hx py hy ne dp nh off]
    simp [bill, off, estimateAt, dp]
  rw [receipt, net, edge_post geo hp.symm px hx py hy ne, edge_post geo hp hx px hy py ne]
  by_cases d : G.degree x = 5 ∧ G.degree y = 5
  · by_cases s : G.degree p = 7
    · simpa [dp, bill, gift, d, d.1, d.2, nh, off, supplement, estimateAt,
        parcel, pointer, Aim, s] using (twice (G := G) (p := p) (x := x) (y := y))
    simp [dp, bill, s, off, supplement, estimateAt, d, pointer, Aim]
  simp [dp, bill, off, supplement, estimateAt, gift, d]

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
