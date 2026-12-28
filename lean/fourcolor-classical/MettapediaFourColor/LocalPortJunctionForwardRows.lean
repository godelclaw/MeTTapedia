import MettapediaFourColor.LocalPortJunctionTips
import MettapediaFourColor.LocalPortJunctionForwardTips

/-!
# The oriented seven with two successive arms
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

namespace ForwardTips

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {h u q p s k g a e f m n j v i o l b c d : W}
    (rowH : RimAt R h ![a, p, c, d, u, g, q])
    (rowU : RimAt R u ![h, d, e, s, g])
    (rowQ : RimAt R q ![h, g, j, k, a])
    (rowP : RimAt R p ![h, a, l, b, c])
    (rowS : RimAt R s ![u, e, f, m, g])
    (rowK : RimAt R k ![q, j, v, i, a])
    (rowG : RimAt R g ![h, u, s, m, n, j, q])
    (rowA : RimAt R a ![h, q, k, i, o, l, p])
    (dh : G.degree h = 7) (du : G.degree u = 5) (dq : G.degree q = 5)
    (dp : G.degree p = 5) (ds : G.degree s = 5) (dk : G.degree k = 5)
    (dg : G.degree g = 7) (da : G.degree a = 7) :
    Chart frame R ![h, u, q, p, s, k, g, a, e, f, m, n, j, v, i, o, l, b, c, d] where
  size := by
    intro u
    change Fin 8 at u
    fin_cases u
    exacts [dh, du, dq, dp, ds, dk, dg, da]
  turn := by
    intro w y
    change Fin 8 at w
    fin_cases w
    · change Fin 7 at y
      fin_cases y
      exacts [rowH.order 3, rowH.order 2, rowH.order 1, rowH.order 0,
        rowH.order 6, rowH.order 5, rowH.order 4]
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
      exacts [rowS.order 4, rowS.order 3, rowS.order 2, rowS.order 1,
        rowS.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowK.order 4, rowK.order 3, rowK.order 2, rowK.order 1,
        rowK.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowG.order 6, rowG.order 5, rowG.order 4, rowG.order 3,
        rowG.order 2, rowG.order 1, rowG.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowA.order 6, rowA.order 5, rowA.order 4, rowA.order 3,
        rowA.order 2, rowA.order 1, rowA.order 0]

end ForwardTips

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
