import MettapediaFourColor.StraightBranchWide

/-!
# Locating the shared ends of two consecutive stars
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

variable [Finite W]
include geo

theorem left_tip (dh : 6 ≤ G.degree h) (rp : RimAt R p ![h, a, b, c, d])
    (m : Bump G p a) : G.degree b = 5 := by
  let _ := Fintype.ofFinite W
  obtain ⟨z, pz, az, dz⟩ := m
  have two : z = h ∨ z = b :=
    two_facets geo (rp.spoke 1) (rp.spoke 0) (rp.edge geo.triangular 0).symm (rp.spoke 2)
      (rp.edge geo.triangular 1) (rp.dist.ne (by decide : (0 : Fin 5) ≠ 2)) pz az
  rcases two with rfl | rfl <;> omega

theorem right_tip (dh : 6 ≤ G.degree h) (rp : RimAt R p ![h, a, b, c, d])
    (m : Bump G p d) : G.degree c = 5 := by
  let _ := Fintype.ofFinite W
  obtain ⟨z, pz, az, dz⟩ := m
  have two : z = h ∨ z = c :=
    two_facets geo (rp.spoke 4) (rp.spoke 0) (rp.edge geo.triangular 4) (rp.spoke 3)
      (rp.edge geo.triangular 3).symm (rp.dist.ne (by decide : (0 : Fin 5) ≠ 3)) pz az
  rcases two with rfl | rfl <;> omega

theorem joinEight (size : G.degree p = 8)
    (first : Corner R p a h) (next : Corner R p b a)
    (prev : Corner R p d c) (last : Corner R p h d) :
    ∃ u v t, RimAt R p ![h, a, b, u, v, t, c, d] := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo size first
  have r2 : r 2 = b := by
    have t : Corner R p (r 2) (r 1) := row.order 1
    rw [r1] at t
    exact corner_left_unique t next
  have r7 : r 7 = d := by
    have t : Corner R p (r 0) (r 7) := row.order 7
    rw [r0] at t
    exact distinct_next R t last
  have r6 : r 6 = c := by
    have t : Corner R p (r 7) (r 6) := row.order 6
    rw [r7] at t
    exact distinct_next R t prev
  have eq : r = ![h, a, b, r 3, r 4, r 5, c, d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_, _, _, row⟩

theorem bridgeEight {x y : W} (size : G.degree p = 8)
    (l : RimAt R a ![h, u, v, b, p]) (r : RimAt R d ![h, p, c, x, y]) :
    ∃ i j t, RimAt R p ![h, a, b, i, j, t, c, d] :=
  joinEight geo size (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (l.order 4)))
    (Corner.rotate _ geo.triangular (l.order 3))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (r.order 1)))
    (Corner.rotate _ geo.triangular (r.order 0))

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
