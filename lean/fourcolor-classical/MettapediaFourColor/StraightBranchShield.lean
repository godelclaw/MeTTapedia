import MettapediaFourColor.StraightBranchRuns

/-!
# A branching triangle excludes a second five across either adjacent gap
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

include geo

/- The fringe needs two sevens only on the marked side. The
opposite wing can have unrestricted neighbours. -/
set_option maxHeartbeats 1400000 in
-- Identify the common tips in the stars around a single marked wing.
theorem one_fringe {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (guard : ∀ x, G.degree x = 5 → (band G x).card ≤ 2)
    (dp : G.degree (r 0) = 5) (dq : G.degree (r 1) = 5)
    (marked : Tag G (r 0)) (cz : z ∈ centres G)
    (pz : G.Adj (r 0) z) (qz : G.Adj (r 1) z)
    (dd : G.degree (r 5) = 5) : Found Fringe.frame R := by
  have dz := (mem_centre.mp cz).1
  obtain ⟨i, j, v, rp, rq, dv⟩ :=
    pairRows geo dh dp dq ⟨z, pz, qz, dz⟩ (row.order 6) (row.order 0) (row.order 1)
  have pq := row.edge geo.triangular 0
  have ne : h ≠ v := by rintro rfl; omega
  have vz : z = v := by
    rcases two_facets geo pq (row.spoke 0).symm (row.spoke 1).symm
      (rp.spoke 3) (rq.spoke 2) ne pz qz with rfl | eq
    · omega
    exact eq
  subst v
  obtain ⟨w, rz⟩ := onRight geo dz rp (rq.order 2)
  have L {v} := blade_high (v := v) dq dz marked pq pz qz
  have de : G.degree (r 6) = 7 := L (rp.spoke 1) (rp.dist.ne (by decide : (1 : Fin 5) ≠ 4))
    (rp.dist.ne (by decide : (1 : Fin 5) ≠ 3))
  have di : G.degree i = 7 := L (rp.spoke 2) (rp.dist.ne (by decide : (2 : Fin 5) ≠ 4))
    (rp.dist.ne (by decide : (2 : Fin 5) ≠ 3))
  have dj : G.degree j ≠ 5 := by
    intro dj
    have a := in_band.mpr ⟨pz.symm, dp, _, qz.symm, pq, dq⟩
    have b := in_band.mpr ⟨qz.symm, dq, _, pz.symm, pq.symm, dp⟩
    have c := in_band.mpr ⟨rz.spoke 3, dj, _, qz.symm, rz.edge geo.triangular 3, dq⟩
    rcases third_band a b pq.ne (guard _ dz) c with u | u
    · exact rz.dist.ne (by decide : (3 : Fin 5) ≠ 0) u
    exact rz.dist.ne (by decide : (3 : Fin 5) ≠ 4) u
  have dw := middle_five cz rz (show G.degree i ≠ 5 by omega) dj
  obtain ⟨k, l, rw⟩ := spoke geo dw (rz.order 1) (rz.order 2)
  obtain ⟨j0, m, rd⟩ := spoke geo dd (row.order 4) (row.order 5)
  obtain ⟨n, o, re⟩ := Junction.bridge geo de rd rp
  obtain ⟨l1, k', ri⟩ := joinSeven geo di
    (Corner.rotate _ geo.triangular (rp.order 1))
    (Corner.rotate _ geo.triangular (re.order 4))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rz.order 1)))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rp.order 2)))
  have eq : k' = k := distinct_next R (ri.order 4)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rw.order 1)))
  subst k'
  exact ⟨_, Fringe.assemble (display row) rq rp rz rw re ri rd dh dq dp dz dw de di dd⟩

theorem shield (ok : Clear R) (ds : G.degree a = 7) (dh : G.degree h = 7)
    (dx : G.degree x = 5) (dy : G.degree y = 5) (dv : G.degree v = 5)
    (marked : Tag G x) (pair : ∃ z, z ∈ centres G ∧ G.Adj x z ∧ G.Adj y z) (xy : G.Adj x y)
    (ax : G.Adj a x) (ay : G.Adj a y) (ah : G.Adj a h) (hx : G.Adj h x)
    (av : G.Adj a v) (hv : G.Adj h v) (ne : v ≠ x) : False := by
  obtain ⟨z, cz, xz, yz⟩ := pair
  obtain ⟨r, row, rfl⟩ := RimAt.around geo ds ax
  have E := row.edge geo.triangular
  have C {u} (e : G.Adj a u) (f : G.Adj (r 0) u) : u = r 1 ∨ u = r 6 :=
    two_facets geo (row.spoke 0) (row.spoke 1) (E 0) (row.spoke 6) (E 6).symm
      (row.dist.ne (by decide)) e f
  rcases C ay xy with rfl | rfl
  · rcases C ah hx.symm with rfl | rfl
    · omega
    rcases two_facets geo (row.spoke 6) (row.spoke 0) (E 6) (row.spoke 5) (E 5).symm
        (row.dist.ne (by decide)) av hv with e | e
    · exact ne e
    exact ok.front (.inl (one_fringe geo ds row
      (fun _ => band_small geo ok.still.guards) dx dy marked
      cz xz yz (e ▸ dv)))
  rcases C ah hx.symm with rfl | rfl
  · rcases two_facets geo (row.spoke 1) (row.spoke 0) (E 0).symm (row.spoke 2) (E 1)
        (row.dist.ne (by decide)) av hv with e | e
    · exact ne e
    have d : G.degree (r 2) = 5 := e ▸ dv
    exact ok.back (.inl (one_fringe (reflect_geo geo) ds (backRow row 0)
      (fun _ => band_small geo ok.still.guards) dx dy marked cz xz yz d))
  omega

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
include dh row

/-- The gap to either side of the middle singleton faces another five.
If its two other neighbours form a triangle with it, neither can branch. -/
theorem plain_middle (ok : Clear R) (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5)
    (marked : Tag G (r 6)) : Badge G (r 6) := by
  obtain ⟨⟨df, x, px, fx, dx⟩, ⟨da, y, py, ay, dy⟩⟩ :=
    aims geo dh (row.add 6) g f a marked
  change G.Adj (r 6) x at px
  change G.Adj (r 6) y at py
  have xy : x ≠ y := by
    rintro rfl
    obtain ⟨i, j, rp⟩ := spoke geo g (row.order 5) (row.order 6)
    have X : x = i := by
      rcases two_facets geo (rp.spoke 1) (rp.spoke 0) (rp.edge geo.triangular 0).symm
          (rp.spoke 2) (rp.edge geo.triangular 1) (rp.dist.ne (by decide)) px fx with m | m
      · change x = h at m
        subst x
        omega
      exact m
    subst x
    exact rp.no_chord geo 4 2 (by decide) (by decide) ay
  have link : G.Adj x y := by
    obtain ⟨m, n, pm, pn, mn, dm, dn⟩ := marked.1
    have V {z} := third (z := z) pm pn dm dn mn.ne marked.2
    rcases V px dx with rfl | rfl <;> rcases V py dy with rfl | rfl <;>
      first | exact (xy rfl).elim | exact mn | exact mn.symm
  refine ⟨marked.clear, marked.1, ?_⟩
  intro t pt dt
  refine ⟨tag_bump marked pt dt, ?_⟩
  by_contra! big
  have m : t ∈ centres G := mem_centre.mpr ⟨dt, big⟩
  have E := row.edge geo.triangular
  rcases third px py dx dy xy marked.2 pt dt with rfl | rfl
  · exact shield geo ok da dh g dy b marked ⟨_, m, px, link.symm⟩ py (E 6).symm ay
      (row.spoke 0).symm (row.spoke 6) (E 0) (row.spoke 1) (row.dist.ne (by decide))
  exact shield geo ok df dh g dx e marked ⟨_, m, py, link⟩ px (E 5) fx
    (row.spoke 5).symm (row.spoke 6) (E 4).symm (row.spoke 4) (row.dist.ne (by decide))

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
