import MettapediaFourColor.LocalPortJunctionTips
import MettapediaFourColor.LocalPortJunctionWideSpan

/-!
# A branching triangle and an opposite pentagon with one arm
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

namespace WideSpan

set_option maxHeartbeats 1300000 in
-- Check all oriented corners against the chart.
theorem assemble {h p q c z t w j a b i k l m n o v x y e0 j0 d e : W}
    (rowH : RimAt R h ![p, q, a, b, c, d, e])
    (rowP : RimAt R p ![h, e, i, z, q])
    (rowQ : RimAt R q ![h, p, z, j, a])
    (rowC : RimAt R c ![h, b, t, j0, d])
    (rowZ : RimAt R z ![p, i, w, j, q])
    (rowT : RimAt R t ![b, y, e0, j0, c])
    (rowW : RimAt R w ![z, i, k, l, j])
    (rowJ : RimAt R j ![q, z, w, l, m, n, a])
    (rowA : RimAt R a ![h, q, j, n, o, v, b])
    (rowB : RimAt R b ![h, a, v, x, y, t, c])
    (dh : G.degree h = 7) (dp : G.degree p = 5) (dq : G.degree q = 5)
    (dc : G.degree c = 5) (dz : G.degree z = 5) (dt : G.degree t = 5)
    (dw : G.degree w = 5) (dj : G.degree j = 7) (da : G.degree a = 7)
    (db : G.degree b = 7) :
    Chart frame R ![h, p, q, c, z, t, w, j, a, b, i, k, l, m, n, o, v, x, y, e0, j0, d, e] where
  size := by
    intro u
    change Fin 10 at u
    fin_cases u
    exacts [dh, dp, dq, dc, dz, dt, dw, dj, da, db]
  turn := by
    intro w y
    change Fin 10 at w
    fin_cases w
    · change Fin 7 at y
      fin_cases y
      exacts [rowH.order 6, rowH.order 5, rowH.order 4, rowH.order 3,
        rowH.order 2, rowH.order 1, rowH.order 0]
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
      exacts [rowC.order 4, rowC.order 3, rowC.order 2, rowC.order 1,
        rowC.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowZ.order 4, rowZ.order 3, rowZ.order 2, rowZ.order 1,
        rowZ.order 0]
    · change Fin 5 at y
      fin_cases y
      exacts [rowT.order 3, rowT.order 2, rowT.order 1, rowT.order 0,
        rowT.order 4]
    · change Fin 5 at y
      fin_cases y
      exacts [rowW.order 4, rowW.order 3, rowW.order 2, rowW.order 1,
        rowW.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowJ.order 6, rowJ.order 5, rowJ.order 4, rowJ.order 3,
        rowJ.order 2, rowJ.order 1, rowJ.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowA.order 6, rowA.order 5, rowA.order 4, rowA.order 3,
        rowA.order 2, rowA.order 1, rowA.order 0]
    · change Fin 7 at y
      fin_cases y
      exacts [rowB.order 6, rowB.order 5, rowB.order 4, rowB.order 3,
        rowB.order 2, rowB.order 1, rowB.order 0]

end WideSpan

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
