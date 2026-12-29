import MettapediaFourColor.StraightBranchMixRates
import MettapediaFourColor.StraightBranchMixFlaps

/-!
# Reading each possible charge through the two common faces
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

namespace Mix
open Port.Height.Flood

variable [Finite W]
include geo

theorem readFee (dp : G.degree p = 5) (tall : Tall G p) (tri : Triangle G p)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) :
    amount (key G x) (key G h) (key G y) ≤ fee G p h := by
  simp only [amount, zero, two, fee, not_true_eq_false, tall, and_false, ↓reduceIte]
  by_cases dh : G.degree h = 7
  · rw [ite_eq_right (by omega : G.degree h ≠ 5), ite_eq_left dh,
      price geo ph px hx py hy ne dp dh]
    by_cases left : G.degree x = 5 <;> by_cases right : G.degree y = 5 <;>
      simp [dh, Relief.price, arm, left, right]
  rw [ite_eq_right dh, Relief.fee geo dp ph px hx py hy ne]
  by_cases e : G.degree h = 5 <;> simp [e, dh, tri]

theorem readSide (dh : G.degree h = 7)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y)
    (pa : G.Adj p a) (xa : G.Adj x a) (sep : h ≠ a) :
    tollAt G p h x ≤ half (key G x) (key G y) (key G a) := by
  rw [tollAt]
  split
  · rename_i ok
    have := ok.2.2.1
    rw [half, ite_eq_left (two.mpr ⟨by omega, by omega⟩),
      facing, propext (flaps geo ph px hx py hy ne).1,
      propext (flaps geo px ph hx.symm pa xa sep).1]
    simp [zero, dh, show G.degree x ≠ 5 by omega]
  exact Nat.zero_le _

theorem readAngle (ph : G.Adj p h)
    (px : G.Adj p x) (hx : G.Adj h x) (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y)
    (pa : G.Adj p a) (xa : G.Adj x a) (ha : h ≠ a)
    (pb : G.Adj p b) (yb : G.Adj y b) (hb : h ≠ b) :
    tollTo G p h ≤ angle (key G a) (key G x) (key G h) (key G y) (key G b) := by
  let _ := Fintype.ofFinite W
  rw [angle]
  by_cases dh : G.degree h = 7
  · rw [ite_eq_left (one.mpr dh)]
    have sub : ({x,y} : Finset W) ⊆ G.neighborFinset h := by
      simp [Finset.insert_subset_iff, hx, hy]
    have eq : tollTo G p h = ∑ g ∈ ({x,y} : Finset W), tollAt G p h g := by
      symm
      refine Finset.sum_subset sub ?_
      intro g mg off
      have no : ¬ Active G p h g := by
        intro hit
        have a := two_facets geo ph px hx py hy ne hit.2.2.2.1 ((G.mem_neighborFinset _ _).mp mg)
        exact off (by simpa using a)
      simp [tollAt, no]
    rw [eq, Finset.sum_insert (by simp [ne]), Finset.sum_singleton]
    exact Nat.add_le_add (readSide geo dh ph px hx py hy ne pa xa ha)
      (readSide geo dh ph py hy px hx ne.symm pb yb hb)
  simp [one, dh, tollTo, tollAt, Active]

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
