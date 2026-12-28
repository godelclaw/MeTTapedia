import MettapediaFourColor.LocalPortJunctionThreeRuns
import MettapediaFourColor.LocalPortJunctionOctagon

/-!
# Assembling two pairs and a singleton around an eight

Each row lists the neighbours in outward order. The chart reads
them in the reverse direction, following the vertex rotation.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

namespace Octagon

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {h p q u v w t s i a l x r c y m z n o b j d : W}
    (rowH : RimAt R h ![p, q, c, u, v, a, w, d])
    (rowP : RimAt R p ![h, d, l, t, q])
    (rowQ : RimAt R q ![h, p, t, r, c])
    (rowU : RimAt R u ![h, c, y, s, v])
    (rowV : RimAt R v ![h, u, s, z, a])
    (rowW : RimAt R w ![h, a, i, j, d])
    (rowT : RimAt R t ![p, l, x, r, q])
    (rowS : RimAt R s ![u, y, m, z, v])
    (rowI : RimAt R i ![a, o, b, j, w])
    (rowA : RimAt R a ![h, v, z, n, o, i, w])
    (dh : G.degree h = 8) (dp : G.degree p = 5) (dq : G.degree q = 5)
    (du : G.degree u = 5) (dv : G.degree v = 5) (dw : G.degree w = 5)
    (dt : G.degree t = 5) (ds : G.degree s = 5) (di : G.degree i = 5)
    (da : G.degree a = 7) :
    Chart frame R ![h, p, q, u, v, w, t, s, i, a, l, x, r, c, y, m, z, n, o, b, j, d] where
  size := by
    intro u
    change Fin 10 at u
    fin_cases u
    exacts [dh, dp, dq, du, dv, dw, dt, ds, di, da]
  turn := by
    intro w y
    change Fin 10 at w
    fin_cases w
    · change Fin 8 at y
      fin_cases y
      exacts [rowH.order 7, rowH.order 6, rowH.order 5, rowH.order 4,
        rowH.order 3, rowH.order 2, rowH.order 1, rowH.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowP.order 4, rowP.order 3, rowP.order 2, rowP.order 1,
        rowP.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowQ.order 4, rowQ.order 3, rowQ.order 2, rowQ.order 1,
        rowQ.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowU.order 4, rowU.order 3, rowU.order 2, rowU.order 1,
        rowU.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowV.order 4, rowV.order 3, rowV.order 2, rowV.order 1,
        rowV.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowW.order 4, rowW.order 3, rowW.order 2, rowW.order 1,
        rowW.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowT.order 4, rowT.order 3, rowT.order 2, rowT.order 1,
        rowT.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowS.order 4, rowS.order 3, rowS.order 2, rowS.order 1,
        rowS.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowI.order 3, rowI.order 2, rowI.order 1, rowI.order 0,
        rowI.order 4]
    · change Fin 7 at y
      fin_cases y
      exacts [rowA.order 6, rowA.order 5, rowA.order 4, rowA.order 3,
        rowA.order 2, rowA.order 1, rowA.order 0]

end Octagon

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
