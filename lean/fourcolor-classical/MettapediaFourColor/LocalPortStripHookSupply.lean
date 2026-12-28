import MettapediaFourColor.LocalPortStripHookPaint
import MettapediaFourColor.LocalPortStripHookRows

/-!
# Recognize the five triangles with one four-triangle turn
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


set_option maxHeartbeats 1500000 in
omit [Finite W] in
theorem assemble
    (rowP : RimAt R p ![z,y,j,b,x])
    (rowZ : RimAt R z ![p,x,l,a,t,y])
    (rowY : RimAt R y ![p,z,t,s,i,j])
    (rowT : RimAt R t ![y,z,a,e,r,s])
    (rowS : RimAt R s ![y,t,r,g,h,i])
    (rowR : RimAt R r ![s,t,e,m,f,g])
    (rowE : RimAt R e ![r,t,a,k,m])
    (dp : G.degree p = 5) (dz : G.degree z = 6) (dy : G.degree y = 6) (dt : G.degree t = 6)
    (ds : G.degree s = 6) (dr : G.degree r = 6) (de : G.degree e = 5) :
    Chart frame R ![p,z,y,t,s,r,e,j,b,x,l,a,k,m,f,g,h,i] where
  size := by
    intro m
    change Fin 7 at m
    fin_cases m
    exacts [dp,dz,dy,dt,ds,dr,de]
  turn := by
    intro m l
    change Fin 7 at m
    fin_cases m
    · change Fin 5 at l
      fin_cases l
      exacts [rowP.order 3, rowP.order 2, rowP.order 1, rowP.order 0, rowP.order 4]
    · change Fin 6 at l
      fin_cases l
      exacts [rowZ.order 4, rowZ.order 3, rowZ.order 2, rowZ.order 1, rowZ.order 0, rowZ.order 5]
    · change Fin 6 at l
      fin_cases l
      exacts [rowY.order 4, rowY.order 3, rowY.order 2, rowY.order 1, rowY.order 0, rowY.order 5]
    · change Fin 6 at l
      fin_cases l
      exacts [rowT.order 4, rowT.order 3, rowT.order 2, rowT.order 1, rowT.order 0, rowT.order 5]
    · change Fin 6 at l
      fin_cases l
      exacts [rowS.order 4, rowS.order 3, rowS.order 2, rowS.order 1, rowS.order 0, rowS.order 5]
    · change Fin 6 at l
      fin_cases l
      exacts [rowR.order 4, rowR.order 3, rowR.order 2, rowR.order 1, rowR.order 0, rowR.order 5]
    · change Fin 5 at l
      fin_cases l
      exacts [rowE.order 3, rowE.order 2, rowE.order 1, rowE.order 0, rowE.order 4]

include geo in
theorem supply (rowZ : RimAt R z ![p,x,l,a,t,y]) (rowT : RimAt R t ![y,z,a,e,r,s])
    (dp : G.degree p = 5) (dz : G.degree z = 6) (dy : G.degree y = 6)
    (dt : G.degree t = 6) (ds : G.degree s = 6) (dr : G.degree r = 6) (de : G.degree e = 5) :
    ∃ k : Fin 18 → W, Chart frame R k ∧ k 1 = z := by
  obtain ⟨b,i,j,rp,ry⟩ := heads geo rowZ rowT dp dy
  obtain ⟨g,h,rs⟩ := shoulder geo rowT ry ds
  obtain ⟨m,f,rr⟩ := grow geo dr
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R t s r from rowT.order 4)))
    (Corner.rotate _ geo.triangular (show Corner R t r e from rowT.order 3))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R s g r from rs.order 2)))
  obtain ⟨k,re⟩ := Stair.end_row geo de
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R t r e from rowT.order 3)))
    (Corner.rotate _ geo.triangular (show Corner R t e a from rowT.order 2))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R r m e from rr.order 2)))
  exact ⟨_,assemble rp rowZ ry rowT rs rr re dp dz dy dt ds dr de,rfl⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
