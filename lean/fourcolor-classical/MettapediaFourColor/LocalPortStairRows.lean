import MettapediaFourColor.LocalPortStairEnd

/-!
# The two sides read one exterior edge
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

include geo in
theorem initial_rows (rowZ : RimAt R z ![x,p,c,d,t,y]) (rowT : RimAt R t ![y,z,d,e,f,q])
    (dp : G.degree p = 5) (dx : G.degree x = 6) (dy : G.degree y = 6) :
    ∃ a b h i j, RimAt R p ![z,x,a,b,c] ∧ RimAt R x ![p,z,y,i,j,a] ∧
                   RimAt R y ![x,z,t,q,h,i] := by
  have l := Corner.rotate _ geo.triangular (show Corner R z p x from rowZ.order 0)
  have m := Corner.rotate _ geo.triangular (show Corner R z x y from rowZ.order 5)
  have r := Corner.rotate _ geo.triangular (show Corner R t y q from rowT.order 5)
  obtain ⟨i,j,a,rowX⟩ := flank geo dx (Corner.rotate _ geo.triangular l) m
  have u := Corner.rotate _ geo.triangular (show Corner R x p a from rowX.order 5)
  have v := Corner.rotate _ geo.triangular (show Corner R z c p from rowZ.order 1)
  obtain ⟨b,rowP⟩ := end_row geo dp l u (Corner.rotate _ geo.triangular v)
  obtain ⟨s,rowY,s0,s1⟩ := RimAt.start geo dy (Corner.rotate _ geo.triangular m)
  have s2 : s 2 = t := by
    have w : Corner R y (s 2) (s 1) := rowY.order 1
    rw [s1] at w
    exact corner_left_unique w (Corner.rotate _ geo.triangular
      (show Corner R z y t from rowZ.order 4))
  have s3 : s 3 = q := by
    have w : Corner R y (s 3) (s 2) := rowY.order 2
    rw [s2] at w
    exact corner_left_unique w r
  have s5 : s 5 = i := by
    have w : Corner R y (s 0) (s 5) := rowY.order 5
    rw [s0] at w
    exact Plate.distinct_next R w (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R x i y from rowX.order 2)))
  have eq : s = ![x,z,t,q,s 4,i] := by
    funext k
    fin_cases k <;> first | rfl | assumption
  rw [eq] at rowY
  exact ⟨_,_,_,_,_,rowP,rowX,rowY⟩

include geo in
theorem rows (rowZ : RimAt R z ![x,p,c,d,t,y]) (rowT : RimAt R t ![y,z,d,e,f,q])
    (dp : G.degree p = 5) (dx : G.degree x = 6) (dy : G.degree y = 6)
    (dq : G.degree q = 5) :
    ∃ a b g h i j, RimAt R p ![z,x,a,b,c] ∧ RimAt R x ![p,z,y,i,j,a] ∧
                   RimAt R y ![x,z,t,q,h,i] ∧ RimAt R q ![y,t,f,g,h] := by
  obtain ⟨a,b,h,i,j,rowP,rowX,rowY⟩ := initial_rows geo rowZ rowT dp dx dy
  have r := Corner.rotate _ geo.triangular (show Corner R t y q from rowT.order 5)
  have u' := Corner.rotate _ geo.triangular (show Corner R t q f from rowT.order 4)
  have v' := Corner.rotate _ geo.triangular (show Corner R y h q from rowY.order 3)
  obtain ⟨g,rowQ⟩ := end_row geo dq (Corner.rotate _ geo.triangular r)
    u' (Corner.rotate _ geo.triangular v')
  exact ⟨_,_,_,_,_,_,rowP,rowX,rowY,rowQ⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Stair
