import MettapediaFourColor.LocalPortStairRows

/-!
# The six oriented stars of the strip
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

set_option maxHeartbeats 800000 in
omit [Finite W] in
theorem assemble (rowP : RimAt R p ![z,x,a,b,c]) (rowX : RimAt R x ![p,z,y,i,j,a])
    (rowZ : RimAt R z ![x,p,c,d,t,y]) (rowY : RimAt R y ![x,z,t,q,h,i])
    (rowT : RimAt R t ![y,z,d,e,f,q]) (rowQ : RimAt R q ![y,t,f,g,h])
    (dp : G.degree p = 5) (dx : G.degree x = 6) (dz : G.degree z = 6)
    (dy : G.degree y = 6) (dt : G.degree t = 6) (dq : G.degree q = 5) :
    Chart frame R ![p,x,z,y,t,q,a,b,c,d,e,f,g,h,i,j] where
  size := by
    intro m
    change Fin 6 at m
    fin_cases m
    exacts [dp,dx,dz,dy,dt,dq]
  turn := by
    intro m l
    change Fin 6 at m
    fin_cases m
    · change Fin 5 at l
      fin_cases l
      exacts [rowP.order 3, rowP.order 2, rowP.order 1,
        rowP.order 0, rowP.order 4]
    · change Fin 6 at l
      fin_cases l
      exacts [rowX.order 4, rowX.order 3, rowX.order 2,
        rowX.order 1, rowX.order 0, rowX.order 5]
    · change Fin 6 at l
      fin_cases l
      exacts [rowZ.order 4, rowZ.order 3, rowZ.order 2,
        rowZ.order 1, rowZ.order 0, rowZ.order 5]
    · change Fin 6 at l
      fin_cases l
      exacts [rowY.order 4, rowY.order 3, rowY.order 2,
        rowY.order 1, rowY.order 0, rowY.order 5]
    · change Fin 6 at l
      fin_cases l
      exacts [rowT.order 4, rowT.order 3, rowT.order 2,
        rowT.order 1, rowT.order 0, rowT.order 5]
    · change Fin 5 at l
      fin_cases l
      exacts [rowQ.order 3, rowQ.order 2, rowQ.order 1,
        rowQ.order 0, rowQ.order 4]

include geo in
theorem supply (rowZ : RimAt R z ![x,p,c,d,t,y]) (rowT : RimAt R t ![y,z,d,e,f,q])
    (dp : G.degree p = 5) (dx : G.degree x = 6) (dz : G.degree z = 6)
    (dy : G.degree y = 6) (dt : G.degree t = 6) (dq : G.degree q = 5) :
    ∃ k : Fin 16 → W, Chart frame R k ∧ k 2 = z := by
  obtain ⟨_,_,_,_,_,_,u,v,w,s⟩ := rows geo rowZ rowT dp dx dy dq
  exact ⟨_,assemble u v rowZ w rowT s dp dx dz dy dt dq,rfl⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Stair
