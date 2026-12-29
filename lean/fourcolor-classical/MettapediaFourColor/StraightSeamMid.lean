import MettapediaFourColor.StraightBranchWide

/-!
# A hexagon between two pentagonal stars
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

theorem joinSix (size : G.degree p = 6)
    (first : Corner R p a h) (next : Corner R p b a)
    (prev : Corner R p d c) (last : Corner R p h d) :
    ∃ u, RimAt R p ![h, a, b, u, c, d] := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo size first
  have r2 : r 2 = b := by
    have t : Corner R p (r 2) (r 1) := row.order 1
    rw [r1] at t
    exact corner_left_unique t next
  have r5 : r 5 = d := by
    have t : Corner R p (r 0) (r 5) := row.order 5
    rw [r0] at t
    exact distinct_next R t last
  have r4 : r 4 = c := by
    have t : Corner R p (r 5) (r 4) := row.order 4
    rw [r5] at t
    exact distinct_next R t prev
  have eq : r = ![h, a, b, r 3, c, d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_, row⟩

theorem bridgeSix {x y : W} (size : G.degree p = 6)
    (l : RimAt R a ![h, u, v, b, p]) (r : RimAt R d ![h, p, c, x, y]) :
    ∃ i, RimAt R p ![h, a, b, i, c, d] :=
  joinSix geo size (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (l.order 4)))
    (Corner.rotate _ geo.triangular (l.order 3))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (r.order 1)))
    (Corner.rotate _ geo.triangular (r.order 0))

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
