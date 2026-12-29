import MettapediaFourColor.StraightBranchAxisArm
import MettapediaFourColor.LocalPortWideOuterProng
import MettapediaFourColor.LocalPortWideInnerProng

/-!
# A pair on a triangle across from a seven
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
open Port.Height.Flood

variable [Finite W]
include geo

set_option maxHeartbeats 2100000 in
-- The singleton opposite a triangle on an eight.
theorem blockOuterProng {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v3 : G.degree (r 3) = 5) (v4 : G.degree (r 4) = 5)
    (v6 : G.degree (r 6) = 5) (v5 : G.degree (r 5) = 7)
    (m0 : Bump G (r 0) (r 1)) (m6 : Bump G (r 6) (r 5)) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 7) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l3, t3, s3⟩ := spoke geo v3 (row.order 2) (row.order 3)
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  have e4 : l4 = t3 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst l4
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  have d0 := right_tip geo (show 6 ≤ G.degree h by omega) s0 m0
  obtain ⟨a0, y0⟩ := onRight geo d0 s0 (s1.order 2)
  obtain ⟨u5, w5, g5⟩ := Junction.bridge geo v5 s4 s6
  have d6 := left_tip geo (show 6 ≤ G.degree h by omega) s6 m6
  obtain ⟨a6, y6⟩ := onLeft geo d6 s6 (g5.order 4)
  refine no OuterProng.contract (z :=
    ![h, r 0, r 1, r 3, r 4, r 6, t0, r 5, l6, l0, a0,
      t1, r 2, l3, t3, t4, u5, w5, a6, t6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [dh, v0, v1, v3, v4, v6, d0, v5, d6]
  intro j u
  change Fin 9 at j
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
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y0.order 4, y0.order 3, y0.order 2, y0.order 1, y0.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [g5.order 6, g5.order 5, g5.order 4, g5.order 3, g5.order 2,
        g5.order 1, g5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y6.order 3, y6.order 2, y6.order 1, y6.order 0, y6.order 4]

set_option maxHeartbeats 2100000 in
-- The pair opposite a triangle on an eight.
theorem blockInnerProng {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v3 : G.degree (r 3) = 5) (v4 : G.degree (r 4) = 5)
    (v6 : G.degree (r 6) = 5) (v5 : G.degree (r 5) = 7)
    (m0 : Bump G (r 0) (r 1)) (m4 : Bump G (r 4) (r 5)) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 7) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l3, t3, s3⟩ := spoke geo v3 (row.order 2) (row.order 3)
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  have e4 : l4 = t3 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst l4
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  have d0 := right_tip geo (show 6 ≤ G.degree h by omega) s0 m0
  obtain ⟨a0, y0⟩ := onRight geo d0 s0 (s1.order 2)
  obtain ⟨u5, w5, g5⟩ := Junction.bridge geo v5 s4 s6
  have d4 := right_tip geo (show 6 ≤ G.degree h by omega) s4 m4
  obtain ⟨a4, y4⟩ := onRight geo d4 s4 (g5.order 2)
  refine no InnerProng.contract (z :=
    ![h, r 0, r 1, r 3, r 4, r 6, t0, r 5, t4, l0, a0,
      t1, r 2, l3, t3, a4, u5, w5, l6, t6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [dh, v0, v1, v3, v4, v6, d0, v5, d4]
  intro j u
  change Fin 9 at j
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
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y0.order 4, y0.order 3, y0.order 2, y0.order 1, y0.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [g5.order 6, g5.order 5, g5.order 4, g5.order 3, g5.order 2,
        g5.order 1, g5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y4.order 4, y4.order 3, y4.order 2, y4.order 1, y4.order 0]

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
