import MettapediaFourColor.StraightBranchSeven

/-!
# A branch has a heptagon with two units to spare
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

/-- A triangle of pentagons has centre z, wings p and q, and the face h
across the wings. We will count the *distinct* h, without choosing an orientation. -/
def Site (G : SimpleGraph W) [G.LocallyFinite] (z h : W) : Prop :=
  z ∈ centres G ∧ G.degree h = 7 ∧ ∃ p q,
    G.degree p = 5 ∧ G.degree q = 5 ∧ G.Adj p q ∧
    G.Adj p z ∧ G.Adj q z ∧ G.Adj h p ∧ G.Adj h q

include geo
theorem find_site (ok : Shape G) (cz : z ∈ centres G) (m : x ∈ band G z) :
    ∃ h, Site G z h := by
  obtain ⟨zx, dx, y, zy, xy, dy⟩ := in_band.mp m
  have tag := ok.tag dx dy xy (show Attached G x y from ⟨z, cz, zx.symm, zy.symm⟩)
  have dz := (mem_centre.mp cz).1
  obtain ⟨r, row, rfl⟩ := RimAt.around geo dx xy
  have E := row.edge geo.triangular
  have result {v} (vx : G.Adj v x) (vy : G.Adj v (r 0)) (ne : v ≠ z) : Site G z v :=
    ⟨cz, blade_high ok dx dy dz tag xy zx.symm zy.symm vx.symm vy.ne ne, _, _,
      dx, dy, xy, zx.symm, zy.symm, vx, vy⟩
  rcases two_facets geo xy (row.spoke 1) (E 0) (row.spoke 4) (E 4).symm
      (row.dist.ne (by decide)) zx.symm zy.symm with rfl | rfl
  · exact ⟨_, result (row.spoke 4).symm (E 4) (row.dist.ne (by decide))⟩
  exact ⟨_, result (row.spoke 1).symm (E 0).symm (row.dist.ne (by decide))⟩

theorem site_row (m : Site G z h) : ∃ r : Fin 7 → W,
    RimAt R h r ∧ G.degree (r 0) = 5 ∧ G.degree (r 1) = 5 ∧
      G.Adj (r 0) z ∧ G.Adj (r 1) z := by
  obtain ⟨_, dh, x, y, dx, dy, xy, xz, yz, hx, hy⟩ := m
  obtain ⟨r, row, rfl⟩ := RimAt.around geo dh hx
  rcases two_facets geo hx (row.spoke 1) (row.edge geo.triangular 0)
      (row.spoke 6) (row.edge geo.triangular 6).symm (row.dist.ne (by decide))
      hy xy with rfl | rfl
  · exact ⟨_, row, dx, dy, xz, yz⟩
  exact ⟨_, row.add 6, dy, dx, yz, xz⟩

variable {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
include dh row

theorem sparse (ok : Clear R) (a : G.degree (r 0) = 5)
    (b : G.degree (r 1) = 5) (m : Attached G (r 0) (r 1)) :
    G.degree (r 2) ≠ 5 ∧ G.degree (r 3) ≠ 5 ∧
      (G.degree (r 4) = 5 → ¬Tag G (r 4)) ∧ G.degree (r 5) ≠ 5 ∧ G.degree (r 6) ≠ 5 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, dg, _, _, dc⟩ :=
    rows geo ok.shape dh a b m (row.order 6) (row.order 0) (row.order 1)
  have f : G.degree (r 5) ≠ 5 := fun e => ok.front (.inl (fringe geo dh row ok.shape a b m e))
  have d : G.degree (r 3) ≠ 5 := fun e => ok.back (.inl (fringe (reflect_geo geo) dh
    (backRow row 1) ok.shape b a (flip m) e))
  change G.degree (r 2) = 7 at dc
  change G.degree (r 6) = 7 at dg
  refine ⟨by omega, d, ?_, f, by omega⟩
  intro e t
  obtain ⟨⟨u, v⟩, _⟩ := aims geo dh (row.add 4) ok.shape.clean e d f t
  exact ok.front (.inr (span geo dh row ok.shape a b m u e v))

attribute [local irreducible] net bonus

omit dh row in
theorem site_light (ok : Clear R) (m : Site G z h) : weight G h ≤ 8 := by
  obtain ⟨s, rr, a, b, x, y⟩ := site_row geo m
  obtain ⟨c, d, e, f, g⟩ := sparse geo m.2.1 rr ok a b ⟨z, m.1, x, y⟩
  have p := first5 geo m.2.1 rr g a b
  have q : net G h (s 1) = 3 := last5 geo m.2.1 (rr.add 1) a b c
  have u : net G h (s 2) = 0 := at_space geo (rr.add 2) c (.inr d)
  have v : net G h (s 3) = 0 := at_space geo (rr.add 3) d (.inl c)
  have w : net G h (s 5) = 0 := at_space geo (rr.add 5) f (.inr g)
  have t : net G h (s 6) = 0 := at_space geo (rr.add 6) g (.inl f)
  have price : net G h (s 4) ≤ 2 := by
    by_cases ds : G.degree (s 4) = 5
    · have l : net G h (s 4) = 2 + (bonus G (s 4) : ℤ) := alone5 geo m.2.1 (rr.add 4) d ds f
      simp [l, bare (e ds)]
    have l : net G h (s 4) = 0 := at_space geo (rr.add 4) ds (.inl d)
    omega
  rw [weight, indexed7 rr, sum7]
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
