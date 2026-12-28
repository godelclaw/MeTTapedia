import MettapediaFourColor.LocalPortJunctionTripod
import MettapediaFourColor.LocalPortJunctionThreeRuns

/-!
# Sharing the corner between every two consecutive pentagons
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

namespace Tripod

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {h u q p x y t m n o b c j z l a : W}
    (rowH : RimAt R h ![u, q, p, c, x, y, a])
    (rowU : RimAt R u ![h, a, m, n, q])
    (rowQ : RimAt R q ![h, u, n, o, p])
    (rowP : RimAt R p ![h, q, o, b, c])
    (rowX : RimAt R x ![h, c, j, t, y])
    (rowY : RimAt R y ![h, x, t, l, a])
    (rowT : RimAt R t ![x, j, z, l, y])
    (dh : G.degree h = 7) (du : G.degree u = 5) (dq : G.degree q = 5)
    (dp : G.degree p = 5) (dx : G.degree x = 5) (dy : G.degree y = 5)
    (dt : G.degree t = 5) :
    Chart frame R ![h, u, q, p, x, y, t, m, n, o, b, c, j, z, l, a] where
  size := by
    intro u
    change Fin 7 at u
    fin_cases u
    exacts [dh, du, dq, dp, dx, dy, dt]
  turn := by
    intro w y
    change Fin 7 at w
    fin_cases w
    · change Fin 7 at y
      fin_cases y
      exacts [rowH.order 6, rowH.order 5, rowH.order 4, rowH.order 3,
        rowH.order 2, rowH.order 1, rowH.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowU.order 4, rowU.order 3, rowU.order 2, rowU.order 1,
        rowU.order 0]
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
      exacts [rowX.order 4, rowX.order 3, rowX.order 2, rowX.order 1,
        rowX.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowY.order 4, rowY.order 3, rowY.order 2, rowY.order 1,
        rowY.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowT.order 4, rowT.order 3, rowT.order 2, rowT.order 1,
        rowT.order 0]

end Tripod

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
