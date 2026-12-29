import MettapediaFourColor.StraightSeamMid
import MettapediaFourColor.StraightBranchAxisArm
import MettapediaFourColor.LocalPortWideSeamSeven

/-!
# Reading the two runs at a hub of degree 7 with a gap of degree 7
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
theorem readSeamSeven {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v3 : G.degree (r 3) = 5) (v4 : G.degree (r 4) = 5)
    (dg : G.degree (r 2) = 7) (m3 : Bump G (r 3) (r 2)) :
    ∃ z, Chart SeamSeven.frame R z ∧ z (SeamSeven.frame.base (0 : Fin 7)) = h := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 6) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l3, t3, s3⟩ := spoke geo v3 (row.order 2) (row.order 3)
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  have e4 : l4 = t3 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst l4
  obtain ⟨a0, a1, gap⟩ := Junction.bridge geo dg s1 s3
  have d3 := left_tip geo (show 6 ≤ G.degree h by omega) s3 m3
  obtain ⟨e3, y3⟩ := onLeft geo d3 s3 (gap.order 4)
  refine ⟨
    ![h, r 0, r 1, r 3, r 4, r 2, l3, l0, t0, t1, a0,
      a1, e3, t3, t4, r 5, r 6], ⟨?_, ?_⟩, rfl⟩
  · intro j
    change Fin 7 at j
    fin_cases j
    exacts [dh, v0, v1, v3, v4, dg, d3]
  intro j u
  change Fin 7 at j
  fin_cases j
  · change Fin 7 at u
    fin_cases u
    exacts [row.order 6, row.order 5, row.order 4, row.order 3, row.order 2,
        row.order 1, row.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s0.order 4, s0.order 3, s0.order 2, s0.order 1, s0.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s1.order 4, s1.order 3, s1.order 2, s1.order 1, s1.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [gap.order 6, gap.order 5, gap.order 4, gap.order 3, gap.order 2,
        gap.order 1, gap.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y3.order 3, y3.order 2, y3.order 1, y3.order 0, y3.order 4]

end Axis
end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
