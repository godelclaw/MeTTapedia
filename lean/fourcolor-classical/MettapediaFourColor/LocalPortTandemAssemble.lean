import MettapediaFourColor.LocalPortTandemRows

/-!
# Reading all seven stars in one orientation
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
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
  (geo : WheelGeometricDomain.Data R) {p a b t d c r u : W}

set_option maxHeartbeats 800000 in
omit [Finite W] in
theorem assemble {e f g i j k m n o : W}
    (left : Bridge.Rows R a b t p ![u,e,f,g,i,j,c,d])
    (right : Bridge.Rows R c d r p ![b,j,k,m,n,o,u,a])
    (hp : G.degree p = 5) (ha : G.degree a = 6) (hb : G.degree b = 6)
    (ht : G.degree t = 5) (hd : G.degree d = 6) (hc : G.degree c = 6)
    (hr : G.degree r = 5) :
    Chart frame R ![p,a,b,t,d,c,r,u,e,f,g,i,j,k,m,n,o] where
  size := by
    intro x
    change Fin 7 at x
    fin_cases x
    exacts [hp,ha,hb,ht,hd,hc,hr]
  turn := by
    intro x y
    change Fin 7 at x
    fin_cases x
    · change Fin 5 at y
      fin_cases y
      exacts [left.bottom.order 2, left.bottom.order 1, left.bottom.order 0,
        left.bottom.order 4, left.bottom.order 3]
    · change Fin 6 at y
      fin_cases y
      exacts [left.hub.order 4, left.hub.order 3, left.hub.order 2,
        left.hub.order 1, left.hub.order 0, left.hub.order 5]
    · change Fin 6 at y
      fin_cases y
      exacts [left.mate.order 5, left.mate.order 4, left.mate.order 3,
        left.mate.order 2, left.mate.order 1, left.mate.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [left.top.order 0, left.top.order 4, left.top.order 3,
        left.top.order 2, left.top.order 1]
    · change Fin 6 at y
      fin_cases y
      exacts [right.mate.order 5, right.mate.order 4, right.mate.order 3,
        right.mate.order 2, right.mate.order 1, right.mate.order 0]
    · change Fin 6 at y
      fin_cases y
      exacts [right.hub.order 1, right.hub.order 0, right.hub.order 5,
        right.hub.order 4, right.hub.order 3, right.hub.order 2]
    · change Fin 5 at y
      fin_cases y
      exacts [right.top.order 4, right.top.order 3, right.top.order 2,
        right.top.order 1, right.top.order 0]

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
