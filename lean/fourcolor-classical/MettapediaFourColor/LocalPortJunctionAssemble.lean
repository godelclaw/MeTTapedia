import MettapediaFourColor.LocalPortJunctionStars

/-!
# Assembling the interior stars at three pentagon runs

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

namespace Fork

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {a l p q k h u v t x b c d e f g j m i o : W}
    (rowA : RimAt R a ![h, q, k, i, o, l, p])
    (rowL : RimAt R l ![a, o, x, b, p])
    (rowP : RimAt R p ![h, a, l, b, c])
    (rowQ : RimAt R q ![h, g, j, k, a])
    (rowK : RimAt R k ![q, j, m, i, a])
    (rowH : RimAt R h ![a, p, c, u, v, g, q])
    (rowU : RimAt R u ![h, c, d, t, v])
    (rowV : RimAt R v ![h, u, t, f, g])
    (rowT : RimAt R t ![u, d, e, f, v])
    (da : G.degree a = 7) (dl : G.degree l = 5) (dp : G.degree p = 5)
    (dq : G.degree q = 5) (dk : G.degree k = 5) (dh : G.degree h = 7)
    (du : G.degree u = 5) (dv : G.degree v = 5) (dt : G.degree t = 5) :
    Chart frame R ![a, l, p, q, k, h, u, v, t, x, b, c, d, e, f, g, j, m, i, o] where
  size := by
    intro u
    change Fin 9 at u
    fin_cases u
    exacts [da, dl, dp, dq, dk, dh, du, dv, dt]
  turn := by
    intro w y
    change Fin 9 at w
    fin_cases w
    · change Fin 7 at y
      fin_cases y
      exacts [rowA.order 4, rowA.order 3, rowA.order 2, rowA.order 1,
        rowA.order 0, rowA.order 6, rowA.order 5]
    · change Fin 5 at y
      fin_cases y
      exacts [rowL.order 4, rowL.order 3, rowL.order 2, rowL.order 1,
        rowL.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowP.order 0, rowP.order 4, rowP.order 3, rowP.order 2,
        rowP.order 1]
    · change Fin 5 at y
      fin_cases y
      exacts [rowQ.order 3, rowQ.order 2, rowQ.order 1, rowQ.order 0,
        rowQ.order 4]
    · change Fin 5 at y
      fin_cases y
      exacts [rowK.order 3, rowK.order 2, rowK.order 1, rowK.order 0,
        rowK.order 4]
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
      exacts [rowV.order 4, rowV.order 3, rowV.order 2, rowV.order 1,
        rowV.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowT.order 4, rowT.order 3, rowT.order 2, rowT.order 1,
        rowT.order 0]

end Fork

namespace Arch

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {a l p q k j h u r s x b c d e f g m n i o : W}
    (rowA : RimAt R a ![h, q, k, i, o, l, p])
    (rowL : RimAt R l ![a, o, x, b, p])
    (rowP : RimAt R p ![h, a, l, b, c])
    (rowQ : RimAt R q ![h, r, j, k, a])
    (rowK : RimAt R k ![q, j, n, i, a])
    (rowJ : RimAt R j ![q, r, m, n, k])
    (rowH : RimAt R h ![a, p, c, d, u, r, q])
    (rowU : RimAt R u ![h, d, e, s, r])
    (rowR : RimAt R r ![h, u, s, g, m, j, q])
    (rowS : RimAt R s ![u, e, f, g, r])
    (da : G.degree a = 7) (dl : G.degree l = 5) (dp : G.degree p = 5)
    (dq : G.degree q = 5) (dk : G.degree k = 5) (dj : G.degree j = 5)
    (dh : G.degree h = 7) (du : G.degree u = 5) (dr : G.degree r = 7)
    (ds : G.degree s = 5) :
    Chart frame R ![a, l, p, q, k, j, h, u, r, s, x, b, c, d, e, f, g, m, n, i, o] where
  size := by
    intro u
    change Fin 10 at u
    fin_cases u
    exacts [da, dl, dp, dq, dk, dj, dh, du, dr, ds]
  turn := by
    intro w y
    change Fin 10 at w
    fin_cases w
    · change Fin 7 at y
      fin_cases y
      exacts [rowA.order 4, rowA.order 3, rowA.order 2, rowA.order 1,
        rowA.order 0, rowA.order 6, rowA.order 5]
    · change Fin 5 at y
      fin_cases y
      exacts [rowL.order 4, rowL.order 3, rowL.order 2, rowL.order 1,
        rowL.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowP.order 0, rowP.order 4, rowP.order 3, rowP.order 2,
        rowP.order 1]
    · change Fin 5 at y
      fin_cases y
      exacts [rowQ.order 3, rowQ.order 2, rowQ.order 1, rowQ.order 0,
        rowQ.order 4]
    · change Fin 5 at y
      fin_cases y
      exacts [rowK.order 3, rowK.order 2, rowK.order 1, rowK.order 0,
        rowK.order 4]
    · change Fin 5 at y
      fin_cases y
      exacts [rowJ.order 4, rowJ.order 3, rowJ.order 2, rowJ.order 1,
        rowJ.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowH.order 6, rowH.order 5, rowH.order 4, rowH.order 3,
        rowH.order 2, rowH.order 1, rowH.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowU.order 4, rowU.order 3, rowU.order 2, rowU.order 1,
        rowU.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowR.order 5, rowR.order 4, rowR.order 3, rowR.order 2,
        rowR.order 1, rowR.order 0, rowR.order 6]
    · change Fin 5 at y
      fin_cases y
      exacts [rowS.order 4, rowS.order 3, rowS.order 2, rowS.order 1,
        rowS.order 0]

end Arch

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
