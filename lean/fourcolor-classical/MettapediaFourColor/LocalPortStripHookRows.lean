import MettapediaFourColor.LocalPortStripInitialRows
import MettapediaFourColor.LocalPortPlateBack

/-!
# Read the first three triangles from either direction
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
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


omit [Finite W] in
theorem reverse_six {u : Fin 6 → W} (h : RimAt R z u) (k : Fin 6) :
    RimAt (reflect R) z (fun i => u (k-i)) := by
  constructor
  · intro i j m
    exact sub_right_inj.mp (h.dist m)
  · intro w e
    obtain ⟨i,rfl⟩ := h.covers e
    exact ⟨k-i,by rw [sub_sub_cancel]⟩
  intro i
  apply reflect_corner.mpr
  have t := h.order (k-(i+1))
  rwa [show k-(i+1)+1 = k-i by abel] at t

include geo
theorem heads (rowZ : RimAt R z ![p,x,l,a,t,y]) (rowT : RimAt R t ![y,z,a,e,r,s])
    (dp : G.degree p = 5) (dy : G.degree y = 6) :
    ∃ b i j, RimAt R p ![z,y,j,b,x] ∧ RimAt R y ![p,z,t,s,i,j] := by
  have h := Corner.rotate _ geo.triangular (show Corner R z p y from rowZ.order 5)
  have m := Corner.rotate _ geo.triangular h
  have n := Corner.rotate _ geo.triangular (show Corner R z y t from rowZ.order 4)
  have r := Corner.rotate _ geo.triangular (show Corner R t y s from rowT.order 5)
  obtain ⟨u,ry,u0,u1⟩ := RimAt.start geo dy m
  have u2 : u 2 = t := by
    have q : Corner R y (u 2) (u 1) := ry.order 1
    rw [u1] at q
    exact corner_left_unique q n
  have u3 : u 3 = s := by
    have q : Corner R y (u 3) (u 2) := ry.order 2
    rw [u2] at q
    exact corner_left_unique q r
  have eq : u = ![p,z,t,s,u 4,u 5] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at ry
  obtain ⟨b,rp⟩ := Stair.end_row geo dp h
    (Corner.rotate _ geo.triangular (show Corner R y p (u 5) from ry.order 5))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R z x p from rowZ.order 0)))
  exact ⟨_,_,_,rp,ry⟩

theorem shoulder (rowT : RimAt R t ![y,z,a,e,r,s]) (rowY : RimAt R y ![p,z,t,s,i,j])
    (ds : G.degree s = 6) :
    ∃ g h, RimAt R s ![y,t,r,g,h,i] :=
  grow geo ds
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R t y s from rowT.order 5)))
    (Corner.rotate _ geo.triangular (show Corner R t s r from rowT.order 4))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R y i s from rowY.order 3)))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
