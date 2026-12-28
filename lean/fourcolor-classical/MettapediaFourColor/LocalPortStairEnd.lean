import MettapediaFourColor.LocalPortStairPaint
import MettapediaFourColor.LocalPortTandemRows

/-!
# Reading the two vertices at the ends of the strip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Stair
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
  (geo : WheelGeometricDomain.Data R) {p x z y t q a b c d e f g h i j : W}

include geo

/-- Two corners of a pentagon fix the two outside neighbours
next to its internal edge. -/
theorem end_row (size : G.degree p = 5)
    (u : Corner R p x z) (v : Corner R p a x) (w : Corner R p z c) :
    ∃ b, RimAt R p ![z,x,a,b,c] := by
  obtain ⟨s,row,s0,s1⟩ := RimAt.start geo size u
  have s2 : s 2 = a := by
    have l : Corner R p (s 2) (s 1) := row.order 1
    rw [s1] at l
    exact corner_left_unique l v
  have s4 : s 4 = c := by
    have l : Corner R p (s 0) (s 4) := row.order 4
    rw [s0] at l
    exact Plate.distinct_next R l w
  have eq : s = ![z,x,a,s 3,c] := by
    funext k
    fin_cases k <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_,row⟩

theorem flank (size : G.degree x = 6)
    (u : Corner R x z p) (v : Corner R x y z) :
    ∃ i j a, RimAt R x ![p,z,y,i,j,a] := by
  obtain ⟨s,row,s0,s1⟩ := RimAt.start geo size u
  have s2 : s 2 = y := by
    have l : Corner R x (s 2) (s 1) := row.order 1
    rw [s1] at l
    exact corner_left_unique l v
  have eq : s = ![p,z,y,s 3,s 4,s 5] := by
    funext k
    fin_cases k <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_,_,_,row⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Stair
