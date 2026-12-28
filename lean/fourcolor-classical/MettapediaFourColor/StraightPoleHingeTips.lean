import MettapediaFourColor.LocalPortJunctionForwardRows
import MettapediaFourColor.StraightPoleLeafGap

/-!
# Reading the two tips of a heptagon from actual triangles

When a pentagon and a seven have a pentagonal common neighbour,
the rotation determines that neighbour as soon as the other common
neighbour is known to have degree seven. Only the two required tips
have prescribed degrees.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h u v t : W}

include geo

theorem atLeft (dh : G.degree h = 7) (rp : RimAt R p ![h, a, b, c, d])
    (m : Bump G p a) : G.degree b = 5 := by
  let _ := Fintype.ofFinite W
  obtain ⟨z, pz, az, dz⟩ := m
  have two : z = h ∨ z = b :=
    two_facets geo (rp.spoke 1) (rp.spoke 0) (rp.edge geo.triangular 0).symm (rp.spoke 2)
      (rp.edge geo.triangular 1) (rp.dist.ne (by decide : (0 : Fin 5) ≠ 2)) pz az
  rcases two with rfl | rfl <;> omega

theorem atRight (dh : G.degree h = 7) (rp : RimAt R p ![h, a, b, c, d])
    (m : Bump G p d) : G.degree c = 5 := by
  let _ := Fintype.ofFinite W
  obtain ⟨z, pz, az, dz⟩ := m
  have two : z = h ∨ z = c :=
    two_facets geo (rp.spoke 4) (rp.spoke 0) (rp.edge geo.triangular 4) (rp.spoke 3)
      (rp.edge geo.triangular 3).symm (rp.dist.ne (by decide : (0 : Fin 5) ≠ 3)) pz az
  rcases two with rfl | rfl <;> omega

theorem pairRows (dh : G.degree h = 7) (du : G.degree u = 5) (dv : G.degree v = 5)
    (pay : Bump G u v) (left : Corner R h u c) (near : Corner R h v u)
    (right : Corner R h d v) :
    ∃ i j t, RimAt R u ![h, c, i, t, v] ∧ RimAt R v ![h, u, t, j, d] ∧ G.degree t = 5 := by
  obtain ⟨i, t, ru⟩ := spoke geo du left near
  obtain ⟨s, j, rv⟩ := spoke geo dv near right
  have eq : s = t := corner_left_unique (rv.order 1) (Corner.rotate _ geo.triangular (ru.order 3))
  subst s
  exact ⟨i, j, t, ru, rv, atRight geo dh ru pay⟩

def Forward (R : Data G) (h : W) : Prop :=
  ∃ z, Chart ForwardTips.frame R z ∧ z (ForwardTips.frame.base (0 : Fin 8)) = h

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
  (da : G.degree (r 0) = 7) (dp : G.degree (r 1) = 5)
  (du : G.degree (r 4) = 5) (dg : G.degree (r 5) = 7) (dq : G.degree (r 6) = 5)
include dh row da dp du dq

set_option maxHeartbeats 1300000 in
-- Instantiate all nine oriented stars with their common boundary.
theorem fork (dv : G.degree (r 3) = 5) (pair : Bump G (r 3) (r 4))
    (p : Bump G (r 1) (r 0)) (q : Bump G (r 6) (r 0)) :
    ∃ z, Chart Fork.frame R z ∧ z (Fork.frame.base (5 : Fin 9)) = h := by
  obtain ⟨l, b, rp⟩ := spoke geo dp (row.order 0) (row.order 1)
  obtain ⟨j, k, rq⟩ := spoke geo dq (row.order 5) (row.order 6)
  have dl := atLeft geo dh rp p
  have dk := atRight geo dh rq q
  obtain ⟨i, o, ra⟩ := Junction.bridge geo da rq rp
  obtain ⟨x, rl⟩ := onLeft geo dl rp (ra.order 4)
  obtain ⟨m, rk⟩ := onRight geo dk rq (ra.order 2)
  obtain ⟨d, f, t, ru, rv, dt⟩ :=
    pairRows geo dh dv du pair (row.order 2) (row.order 3) (row.order 4)
  obtain ⟨e, rt⟩ := onRight geo dt ru (rv.order 2)
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, Fork.assemble ra rl rp rq rk rh ru rv rt da dl dp dq dk dh dv du dt, rfl⟩

include dg

set_option maxHeartbeats 1300000 in
-- Two seven-neighbours determine the remaining rows of this eight-cell chart.
theorem forward (s : Bump G (r 4) (r 5)) (k : Bump G (r 6) (r 0)) : Forward R h := by
  obtain ⟨l, b, rp⟩ := spoke geo dp (row.order 0) (row.order 1)
  obtain ⟨e, y, ru⟩ := spoke geo du (row.order 3) (row.order 4)
  obtain ⟨j, w, rq⟩ := spoke geo dq (row.order 5) (row.order 6)
  have ds := atRight geo dh ru s
  have dk := atRight geo dh rq k
  obtain ⟨i, o, ra⟩ := Junction.bridge geo da rq rp
  obtain ⟨m, n, rg⟩ := Junction.bridge geo dg ru rq
  obtain ⟨v, rk⟩ := onRight geo dk rq (ra.order 2)
  obtain ⟨f, rs⟩ := onRight geo ds ru (rg.order 2)
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, ForwardTips.assemble rh ru rq rp rs rk rg ra dh du dq dp ds dk dg da, rfl⟩

set_option maxHeartbeats 1300000 in
-- Reuse the outer chart with a single required tip at each end.
theorem facing (s : Bump G (r 4) (r 5)) (t : Bump G (r 1) (r 0)) : OuterTips.Found R h := by
  obtain ⟨l, b, rp⟩ := spoke geo dp (row.order 0) (row.order 1)
  obtain ⟨e, y, ru⟩ := spoke geo du (row.order 3) (row.order 4)
  obtain ⟨j, w, rq⟩ := spoke geo dq (row.order 5) (row.order 6)
  have ds := atRight geo dh ru s
  have dl := atLeft geo dh rp t
  obtain ⟨i, o, ra⟩ := Junction.bridge geo da rq rp
  obtain ⟨m, n, rg⟩ := Junction.bridge geo dg ru rq
  obtain ⟨x, rl⟩ := onLeft geo dl rp (ra.order 4)
  obtain ⟨f, rs⟩ := onRight geo ds ru (rg.order 2)
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, OuterTips.assemble rh ru rq rp rs rl rg ra dh du dq dp ds dl dg da, rfl⟩

end
end FourColor.Augment.Local.Straight.Surround.Hinge
