import MettapediaFourColor.LocalPortCappedExtend

/-!
# Orienting the capped wheel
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

set_option maxHeartbeats 800000 in
omit [Finite W] in
theorem assemble {v w x y f i j k l : W}
    (edge : Bridge.Rows R a b q p ![e,u,v,w,x,y,c,d])
    (rowC : RimAt R c ![p,b,y,f,i,d])
    (rowD : RimAt R d ![p,c,i,j,k,e])
    (rowE : RimAt R e ![p,d,k,l,u,a])
    (hp : G.degree p = 5) (hq : G.degree q = 5) (ha : G.degree a = 6)
    (hb : G.degree b = 6) (hc : G.degree c = 6) (hd : G.degree d = 6)
    (he : G.degree e = 6) :
    Chart frame R ![p,q,a,b,c,d,e,u,v,w,x,y,f,i,j,k,l] where
  size := by
    intro m
    change Fin 7 at m
    fin_cases m
    exacts [hp,hq,ha,hb,hc,hd,he]
  turn := by
    intro m y
    change Fin 7 at m
    fin_cases m
    · change Fin 5 at y
      fin_cases y
      exacts [edge.bottom.order 3, edge.bottom.order 2, edge.bottom.order 1,
        edge.bottom.order 0, edge.bottom.order 4]
    · change Fin 5 at y
      fin_cases y
      exacts [edge.top.order 3, edge.top.order 2, edge.top.order 1,
        edge.top.order 0, edge.top.order 4]
    · change Fin 6 at y
      fin_cases y
      exacts [edge.hub.order 4, edge.hub.order 3, edge.hub.order 2,
        edge.hub.order 1, edge.hub.order 0, edge.hub.order 5]
    · change Fin 6 at y
      fin_cases y
      exacts [edge.mate.order 4, edge.mate.order 3, edge.mate.order 2,
        edge.mate.order 1, edge.mate.order 0, edge.mate.order 5]
    · change Fin 6 at y
      fin_cases y
      exacts [rowC.order 4, rowC.order 3, rowC.order 2,
        rowC.order 1, rowC.order 0, rowC.order 5]
    · change Fin 6 at y
      fin_cases y
      exacts [rowD.order 4, rowD.order 3, rowD.order 2,
        rowD.order 1, rowD.order 0, rowD.order 5]
    · change Fin 6 at y
      fin_cases y
      exacts [rowE.order 4, rowE.order 3, rowE.order 2,
        rowE.order 1, rowE.order 0, rowE.order 5]

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Capped
