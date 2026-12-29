import MettapediaFourColor.StraightSeamMid
import MettapediaFourColor.StraightBranchAxisArm
import MettapediaFourColor.LocalPortWideSeamSisters

/-!
# Reading the two runs at a hub of degree 8 with a gap of degree 8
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
theorem readSeamSisters {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v5 : G.degree (r 5) = 5) (v6 : G.degree (r 6) = 5)
    (dg : G.degree (r 4) = 8) (m5 : Bump G (r 5) (r 4))
    (m3 : Bump G (r 3) (r 4)) :
    ∃ z, Chart SeamSisters.frame R z ∧ z (SeamSisters.frame.base (0 : Fin 10)) = h := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 7) (row.order 0)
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
  obtain ⟨l5, t5, s5⟩ := spoke geo v5 (row.order 4) (row.order 5)
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  have e6 : l6 = t5 :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s5.order 3))
  subst l6
  obtain ⟨a0, a1, a2, gap⟩ := bridgeEight geo dg s3 s5
  have d5 := left_tip geo (show 6 ≤ G.degree h by omega) s5 m5
  obtain ⟨e5, y5⟩ := onLeft geo d5 s5 (gap.order 5)
  have d3 := right_tip geo (show 6 ≤ G.degree h by omega) s3 m3
  obtain ⟨e3, y3⟩ := onRight geo d3 s3 (gap.order 2)
  refine ⟨
    ![h, r 0, r 1, r 2, r 3, r 5, r 6, r 4, t3, l5, l0,
      t0, t1, t2, e3, a0, a1, a2, e5, t5, t6, r 7], ⟨?_, ?_⟩, rfl⟩
  · intro j
    change Fin 10 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v5, v6, dg, d3, d5]
  intro j u
  change Fin 10 at j
  fin_cases j
  · change Fin 8 at u
    fin_cases u
    exacts [row.order 7, row.order 6, row.order 5, row.order 4, row.order 3,
        row.order 2, row.order 1, row.order 0]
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
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 8 at u
    fin_cases u
    exacts [gap.order 7, gap.order 6, gap.order 5, gap.order 4, gap.order 3,
        gap.order 2, gap.order 1, gap.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y3.order 4, y3.order 3, y3.order 2, y3.order 1, y3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y5.order 3, y5.order 2, y5.order 1, y5.order 0, y5.order 4]

end Axis
end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
