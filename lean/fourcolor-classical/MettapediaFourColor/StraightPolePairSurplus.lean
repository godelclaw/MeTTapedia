import MettapediaFourColor.StraightPoleSharedRequest

/-!
# Two consecutive hexagons leave at least seventeen units between pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

include geo in
theorem lone_request (cov : Covered G) (closed : NoOpen R) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (ay : G.Adj a y) (az : G.Adj a z)
    (yp : G.Adj y p) (yz : G.Adj y z) (dp : G.degree p = 5)
    (dy : G.degree y = 6) (dz : G.degree z = 6) (cheap : save G y ≤ 8) :
    SingleSite G a y := by
  have wait : 2 ≤ spend G y := by unfold save at cheap; omega
  have upper := wait.trans (min_le_right (slot G y) (required G y))
  have bound : 2 ≤ 2 * (nearBare G y).card := by simpa [required,dy] using upper
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (nearBare G y).card by omega)
  obtain ⟨bare,yb⟩ := near_iff.mp hb
  have low (r) (e : G.Adj y r) (ne : a ≠ r) : G.degree r ≤ 6 := by
    by_contra! h
    have meet : JointAt G y := ⟨a,r,ne,ay.symm,high,e,h⟩
    have := wait.trans (min_le_left (slot G y) (required G y))
    simp [slot,dy,meet] at this
  refine ⟨b,bare,yb,?_⟩
  intro u yu ua ub
  by_cases eq : u = p
  · have := bare_hex geo cov bare.1 bare.2 ub.symm
    rw [eq,dp] at this
    contradiction
  have e := sides geo ay ap yp ua.symm yu az yz eq (by rintro rfl; omega)
  exact common_opens geo cov closed high ap ay az yp yz dp dy dz low bare yb (e ▸ ub)

include geo in
theorem pair_surplus (cov : Covered G) (closed : NoOpen R) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (ay : G.Adj a y) (az : G.Adj a z) (aq : G.Adj a q)
    (yp : G.Adj y p) (yz : G.Adj y z) (zq : G.Adj z q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dz : G.degree z = 6)
    (dq : G.degree q = 5) : 9 ≤ save G y ∨ 9 ≤ save G z := by
  by_contra! bad
  exact no_adjacent_single geo cov high ay az yz
    (lone_request geo cov closed high ap ay az yp yz dp dy dz (Nat.le_of_lt_succ bad.1))
    (lone_request geo cov closed high aq az ay zq yz.symm dq dz dy (Nat.le_of_lt_succ bad.2))

end
end FourColor.Augment.Local.Straight.Surround
