import MettapediaFourColor.LocalPortStripInitialRows
import MettapediaFourColor.LocalPortStripTurnPaint

/-!
# The six-triangle turn with its actual neighbour rows
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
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
theorem assemble (rowP : RimAt R p ![z,x,a,b,c]) (rowX : RimAt R x ![p,z,y,j,k,a])
    (rowZ : RimAt R z ![x,p,c,d,t,y]) (rowY : RimAt R y ![x,z,t,s,i,j])
    (rowT : RimAt R t ![y,z,d,e,r,s]) (rowS : RimAt R s ![y,t,r,g,h,i])
    (rowR : RimAt R r ![s,t,e,m,f,g]) (rowE : RimAt R e ![r,t,d,l,m])
    (dp : G.degree p = 5) (dx : G.degree x = 6) (dz : G.degree z = 6) (dy : G.degree y = 6)
    (dt : G.degree t = 6) (ds : G.degree s = 6) (dr : G.degree r = 6) (de : G.degree e = 5) :
    Chart frame R ![p,x,z,y,t,s,r,e,a,b,c,d,l,m,f,g,h,i,j,k] where
  size := by
    intro m
    change Fin 8 at m
    fin_cases m
    exacts [dp,dx,dz,dy,dt,ds,dr,de]
  turn := by
    intro m l
    change Fin 8 at m
    fin_cases m
    · change Fin 5 at l
      fin_cases l
      exacts [rowP.order 3, rowP.order 2, rowP.order 1, rowP.order 0, rowP.order 4]
    · change Fin 6 at l
      fin_cases l
      exacts [rowX.order 4, rowX.order 3, rowX.order 2, rowX.order 1, rowX.order 0, rowX.order 5]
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
theorem supply (rowZ : RimAt R z ![x,p,c,d,t,y]) (rowT : RimAt R t ![y,z,d,e,r,s])
    (dp : G.degree p = 5) (dx : G.degree x = 6) (dz : G.degree z = 6) (dy : G.degree y = 6)
    (dt : G.degree t = 6) (ds : G.degree s = 6) (dr : G.degree r = 6) (de : G.degree e = 5) :
    ∃ k : Fin 20 → W, Chart frame R k ∧ k 2 = z := by
  obtain ⟨a,b,g,h,i,j,k,rp,rx,ry,rs⟩ := first_rows geo rowZ rowT dp dx dy ds
  obtain ⟨m,f,rr⟩ := grow geo dr
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R t s r from rowT.order 4)))
    (Corner.rotate _ geo.triangular (show Corner R t r e from rowT.order 3))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R s g r from rs.order 2)))
  obtain ⟨l,re⟩ := Stair.end_row geo de
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R t r e from rowT.order 3)))
    (Corner.rotate _ geo.triangular (show Corner R t e d from rowT.order 2))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R r m e from rr.order 2)))
  exact ⟨_,assemble rp rx rowZ ry rowT rs rr re dp dx dz dy dt ds dr de,rfl⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
