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

theorem shield (ok : Clear R) (ds : G.degree a = 7) (dh : G.degree h = 7)
    (dx : G.degree x = 5) (dy : G.degree y = 5) (dv : G.degree v = 5)
    (pair : Attached G x y) (xy : G.Adj x y)
    (ax : G.Adj a x) (ay : G.Adj a y) (ah : G.Adj a h) (hx : G.Adj h x)
    (av : G.Adj a v) (hv : G.Adj h v) (ne : v ≠ x) : False := by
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
    exact ok.front (.inl (fringe geo ds row ok.shape dx dy pair (e ▸ dv)))
  rcases C ah hx.symm with rfl | rfl
  · rcases two_facets geo (row.spoke 1) (row.spoke 0) (E 0).symm (row.spoke 2) (E 1)
        (row.dist.ne (by decide)) av hv with e | e
    · exact ne e
    have d : G.degree (r 2) = 5 := e ▸ dv
    exact ok.back (.inl (fringe (reflect_geo geo) ds (backRow row 0)
      ok.shape dx dy pair d))
  omega

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
include dh row

/-- The gap to either side of the middle singleton faces another five.
If its two other neighbours form a triangle with it, neither can branch. -/
theorem plain_middle (ok : Clear R) (a : G.degree (r 0) ≠ 5) (b : G.degree (r 1) = 5)
    (e : G.degree (r 4) = 5) (f : G.degree (r 5) ≠ 5) (g : G.degree (r 6) = 5)
    (marked : Tag G (r 6)) : Badge G (r 6) := by
  obtain ⟨⟨df, x, px, fx, dx⟩, ⟨da, y, py, ay, dy⟩⟩ :=
    aims geo dh (row.add 6) ok.shape.clean g f a marked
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
  refine ⟨ok.shape.clean _ g marked.1, marked.1, ?_⟩
  intro t pt dt
  refine ⟨tag_bump marked pt dt, ?_⟩
  by_contra! big
  have m : t ∈ centres G := mem_centre.mpr ⟨dt, big⟩
  have E := row.edge geo.triangular
  rcases third px py dx dy xy marked.2 pt dt with rfl | rfl
  · exact shield geo ok da dh g dy b ⟨_, m, px, link.symm⟩ py (E 6).symm ay
      (row.spoke 0).symm (row.spoke 6) (E 0) (row.spoke 1) (row.dist.ne (by decide))
  exact shield geo ok df dh g dx e ⟨_, m, py, link⟩ px (E 5) fx
    (row.spoke 5).symm (row.spoke 6) (E 4).symm (row.spoke 4) (row.dist.ne (by decide))

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
