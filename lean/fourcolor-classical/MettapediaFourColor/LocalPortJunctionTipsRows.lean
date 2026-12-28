import MettapediaFourColor.LocalPortJunctionThreeRuns
import MettapediaFourColor.LocalPortJunctionOuterTips
import MettapediaFourColor.LocalPortJunctionInnerTips

/-!
# Assembling the two placements of the extra tips around a seven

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

namespace OuterTips

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {h u q p s l g a e f m n j k i o x b c d : W}
    (rowH : RimAt R h ![a, p, c, d, u, g, q])
    (rowU : RimAt R u ![h, d, e, s, g])
    (rowQ : RimAt R q ![h, g, j, k, a])
    (rowP : RimAt R p ![h, a, l, b, c])
    (rowS : RimAt R s ![u, e, f, m, g])
    (rowL : RimAt R l ![a, o, x, b, p])
    (rowG : RimAt R g ![h, u, s, m, n, j, q])
    (rowA : RimAt R a ![h, q, k, i, o, l, p])
    (dh : G.degree h = 7) (du : G.degree u = 5) (dq : G.degree q = 5)
    (dp : G.degree p = 5) (ds : G.degree s = 5) (dl : G.degree l = 5)
    (dg : G.degree g = 7) (da : G.degree a = 7) :
    Chart frame R ![h, u, q, p, s, l, g, a, e, f, m, n, j, k, i, o, x, b, c, d] where
  size := by
    intro u
    change Fin 8 at u
    fin_cases u
    exacts [dh, du, dq, dp, ds, dl, dg, da]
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
      exacts [rowL.order 3, rowL.order 2, rowL.order 1, rowL.order 0,
        rowL.order 4]
    · change Fin 7 at y
      fin_cases y
      exacts [rowG.order 6, rowG.order 5, rowG.order 4, rowG.order 3,
        rowG.order 2, rowG.order 1, rowG.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowA.order 6, rowA.order 5, rowA.order 4, rowA.order 3,
        rowA.order 2, rowA.order 1, rowA.order 0]

end OuterTips

namespace InnerTips

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {h u q p s e j k a g f y m n v i o l b c d : W}
    (rowH : RimAt R h ![a, p, c, d, u, g, q])
    (rowU : RimAt R u ![h, d, e, s, g])
    (rowQ : RimAt R q ![h, g, j, k, a])
    (rowP : RimAt R p ![h, a, l, b, c])
    (rowS : RimAt R s ![u, e, y, m, g])
    (rowE : RimAt R e ![u, d, f, y, s])
    (rowJ : RimAt R j ![g, n, v, k, q])
    (rowK : RimAt R k ![q, j, v, i, a])
    (rowA : RimAt R a ![h, q, k, i, o, l, p])
    (rowG : RimAt R g ![h, u, s, m, n, j, q])
    (dh : G.degree h = 7) (du : G.degree u = 5) (dq : G.degree q = 5)
    (dp : G.degree p = 5) (ds : G.degree s = 5) (de : G.degree e = 5)
    (dj : G.degree j = 5) (dk : G.degree k = 5) (da : G.degree a = 7)
    (dg : G.degree g = 7) :
    Chart frame R ![h, u, q, p, s, e, j, k, a, g, f, y, m, n, v, i, o, l, b, c, d] where
  size := by
    intro u
    change Fin 10 at u
    fin_cases u
    exacts [dh, du, dq, dp, ds, de, dj, dk, da, dg]
  turn := by
    intro w y
    change Fin 10 at w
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
      exacts [rowE.order 4, rowE.order 3, rowE.order 2, rowE.order 1,
        rowE.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowJ.order 3, rowJ.order 2, rowJ.order 1, rowJ.order 0,
        rowJ.order 4]
    · change Fin 5 at y
      fin_cases y
      exacts [rowK.order 4, rowK.order 3, rowK.order 2, rowK.order 1,
        rowK.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowA.order 6, rowA.order 5, rowA.order 4, rowA.order 3,
        rowA.order 2, rowA.order 1, rowA.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowG.order 6, rowG.order 5, rowG.order 4, rowG.order 3,
        rowG.order 2, rowG.order 1, rowG.order 0]

end InnerTips

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
