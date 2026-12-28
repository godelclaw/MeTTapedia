import MettapediaFourColor.LocalPortCappedPaint
import MettapediaFourColor.LocalPortTandemRows

/-!
# Passing an exterior position to the next hexagon
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Capped
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment PlanarCuts
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d e q u : W}

include geo in
theorem extend (size : G.degree c = 6) (left : Corner R p c b)
    (right : Corner R p d c) (initial : Corner R b c u) :
    ∃ x y, RimAt R c ![p,b,u,x,y,d] := by
  obtain ⟨s,row,s0,s1⟩ := RimAt.start geo size (Corner.rotate _ geo.triangular left)
  have s2 : s 2 = u := by
    have h : Corner R c (s 2) (s 1) := row.order 1
    rw [s1] at h
    exact corner_left_unique h (Corner.rotate _ geo.triangular initial)
  have s5 : s 5 = d := by
    have h : Corner R c (s 0) (s 5) := row.order 5
    rw [s0] at h
    exact Plate.distinct_next R h
      (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular right))
  have eq : s = ![p,b,u,s 3,s 4,d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_,_,row⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Capped
