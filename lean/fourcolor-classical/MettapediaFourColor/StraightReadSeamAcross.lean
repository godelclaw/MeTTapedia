import MettapediaFourColor.StraightSeamMid
import MettapediaFourColor.StraightBranchAxisArm
import MettapediaFourColor.LocalPortWideSeamAcross

/-!
# Reading the two runs at a hub of degree 9 with a gap of degree 8
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Axis
variable [Finite W]
include geo

set_option maxHeartbeats 2200000 in
-- Checking every consecutive pair in the displayed chart.
theorem readSeamAcross {r : Fin 9 → W} (dh : G.degree h = 9) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) (v6 : G.degree (r 6) = 5)
    (v7 : G.degree (r 7) = 5) (dg : G.degree (r 5) = 8)
    (m6 : Bump G (r 6) (r 5)) (m4 : Bump G (r 4) (r 5)) :
    ∃ z, Chart SeamAcross.frame R z ∧ z (SeamAcross.frame.base (0 : Fin 11)) = h := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 8) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l2, t2, s2⟩ := spoke geo v2 (row.order 1) (row.order 2)
  have e2 : l2 = t1 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst l2
  obtain ⟨l3, t3, s3⟩ := spoke geo v3 (row.order 2) (row.order 3)
  have e3 : l3 = t2 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst l3
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  have e4 : l4 = t3 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst l4
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  obtain ⟨l7, t7, s7⟩ := spoke geo v7 (row.order 6) (row.order 7)
  have e7 : l7 = t6 :=
    corner_left_unique (s7.order 1) (Corner.rotate _ geo.triangular (s6.order 3))
  subst l7
  obtain ⟨a0, a1, a2, gap⟩ := bridgeEight geo dg s4 s6
  have d6 := left_tip geo (show 6 ≤ G.degree h by omega) s6 m6
  obtain ⟨e6, y6⟩ := onLeft geo d6 s6 (gap.order 5)
  have d4 := right_tip geo (show 6 ≤ G.degree h by omega) s4 m4
  obtain ⟨e4, y4⟩ := onRight geo d4 s4 (gap.order 2)
  refine ⟨
    ![h, r 0, r 1, r 2, r 3, r 4, r 6, r 7, r 5, t4, l6,
      l0, t0, t1, t2, t3, e4, a0, a1, a2, e6, t6, t7, r 8], ⟨?_, ?_⟩, rfl⟩
  · intro j
    change Fin 11 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v4, v6, v7, dg, d4, d6]
  intro j u
  change Fin 11 at j
  fin_cases j
  · change Fin 9 at u
    fin_cases u
    exacts [row.order 8, row.order 7, row.order 6, row.order 5, row.order 4,
        row.order 3, row.order 2, row.order 1, row.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s0.order 4, s0.order 3, s0.order 2, s0.order 1, s0.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s1.order 4, s1.order 3, s1.order 2, s1.order 1, s1.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
  · change Fin 8 at u
    fin_cases u
    exacts [gap.order 7, gap.order 6, gap.order 5, gap.order 4, gap.order 3,
        gap.order 2, gap.order 1, gap.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y4.order 4, y4.order 3, y4.order 2, y4.order 1, y4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y6.order 3, y6.order 2, y6.order 1, y6.order 0, y6.order 4]

end Axis
end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
