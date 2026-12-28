import MettapediaFourColor.LocalPortJunctionTips
import MettapediaFourColor.LocalPortJunctionFringe

/-!
# A branching triangle and a five one gap beyond the pair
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

namespace Fringe

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {h q p z w e i d j0 m n o l1 k l j a b c : W}
    (rowH : RimAt R h ![p, q, a, b, c, d, e])
    (rowQ : RimAt R q ![h, p, z, j, a])
    (rowP : RimAt R p ![h, e, i, z, q])
    (rowZ : RimAt R z ![p, i, w, j, q])
    (rowW : RimAt R w ![z, i, k, l, j])
    (rowE : RimAt R e ![h, d, m, n, o, i, p])
    (rowI : RimAt R i ![p, e, o, l1, k, w, z])
    (rowD : RimAt R d ![h, c, j0, m, e])
    (dh : G.degree h = 7) (dq : G.degree q = 5) (dp : G.degree p = 5)
    (dz : G.degree z = 5) (dw : G.degree w = 5) (de : G.degree e = 7)
    (di : G.degree i = 7) (dd : G.degree d = 5) :
    Chart frame R ![h, q, p, z, w, e, i, d, j0, m, n, o, l1, k, l, j, a, b, c] where
  size := by
    intro u
    change Fin 8 at u
    fin_cases u
    exacts [dh, dq, dp, dz, dw, de, di, dd]
  turn := by
    intro w y
    change Fin 8 at w
    fin_cases w
    · change Fin 7 at y
      fin_cases y
      exacts [rowH.order 0, rowH.order 6, rowH.order 5, rowH.order 4,
        rowH.order 3, rowH.order 2, rowH.order 1]
    · change Fin 5 at y
      fin_cases y
      exacts [rowQ.order 4, rowQ.order 3, rowQ.order 2, rowQ.order 1,
        rowQ.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowP.order 4, rowP.order 3, rowP.order 2, rowP.order 1,
        rowP.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowZ.order 3, rowZ.order 2, rowZ.order 1, rowZ.order 0,
        rowZ.order 4]
    · change Fin 5 at y
      fin_cases y
      exacts [rowW.order 4, rowW.order 3, rowW.order 2, rowW.order 1,
        rowW.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowE.order 6, rowE.order 5, rowE.order 4, rowE.order 3,
        rowE.order 2, rowE.order 1, rowE.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowI.order 6, rowI.order 5, rowI.order 4, rowI.order 3,
        rowI.order 2, rowI.order 1, rowI.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowD.order 4, rowD.order 3, rowD.order 2, rowD.order 1,
        rowD.order 0]

end Fringe

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
