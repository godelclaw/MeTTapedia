import MettapediaFourColor.LocalPortStairRows

/-!
# Read a common strip up to its two final triangles
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip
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
  (geo : WheelGeometricDomain.Data R) {p x z y t q a b c d e f g h i j k l m s r : W}

include geo

theorem grow (size : G.degree p = 6)
    (u : Corner R p x z) (v : Corner R p a x) (w : Corner R p z c) :
    ∃ b d, RimAt R p ![z,x,a,b,d,c] := by
  obtain ⟨s,row,s0,s1⟩ := RimAt.start geo size u
  have s2 : s 2 = a := by
    have l : Corner R p (s 2) (s 1) := row.order 1
    rw [s1] at l
    exact corner_left_unique l v
  have s5 : s 5 = c := by
    have l : Corner R p (s 0) (s 5) := row.order 5
    rw [s0] at l
    exact Plate.distinct_next R l w
  have eq : s = ![z,x,a,s 3,s 4,c] := by
    funext k
    fin_cases k <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_,_,row⟩

theorem first_rows (rowZ : RimAt R z ![x,p,c,d,t,y]) (rowT : RimAt R t ![y,z,d,e,r,s])
    (dp : G.degree p = 5) (dx : G.degree x = 6) (dy : G.degree y = 6)
    (ds : G.degree s = 6) :
    ∃ a b g h i j k, RimAt R p ![z,x,a,b,c] ∧ RimAt R x ![p,z,y,j,k,a] ∧
                   RimAt R y ![x,z,t,s,i,j] ∧ RimAt R s ![y,t,r,g,h,i] := by
  obtain ⟨a,b,i,j,k,rp,rx,ry⟩ := Stair.initial_rows geo rowZ rowT dp dx dy
  obtain ⟨g,h,rs⟩ := grow geo ds
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R t y s from rowT.order 5)))
    (Corner.rotate _ geo.triangular (show Corner R t s r from rowT.order 4))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R y i s from ry.order 3)))
  exact ⟨_,_,_,_,_,_,_,rp,rx,ry,rs⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip
