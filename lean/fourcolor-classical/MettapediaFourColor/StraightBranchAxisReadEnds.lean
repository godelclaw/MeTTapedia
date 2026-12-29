import MettapediaFourColor.StraightBranchAxisArm
import MettapediaFourColor.LocalPortWideFourEnd
import MettapediaFourColor.LocalPortWideThreeEnd

/-!
# A short run facing a long one across a seven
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
-- A singleton pointing across a gap toward a quartet.
theorem blockFourEnd {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v5 : G.degree (r 5) = 5) (v4 : G.degree (r 4) = 7)
    (m5 : Bump G (r 5) (r 4)) : False := by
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
  obtain ⟨u4, w4, g4⟩ := Junction.bridge geo v4 s3 s5
  have d5 := left_tip geo (show 6 ≤ G.degree h by omega) s5 m5
  obtain ⟨a5, y5⟩ := onLeft geo d5 s5 (g4.order 4)
  refine no FourEnd.contract (z :=
    ![h, r 0, r 1, r 2, r 3, r 5, r 4, l5, l0, t0, t1,
      t2, t3, u4, w4, a5, t5, r 6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 8 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v5, v4, d5]
  intro j u
  change Fin 8 at j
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
  · change Fin 7 at u
    fin_cases u
    exacts [g4.order 6, g4.order 5, g4.order 4, g4.order 3, g4.order 2,
        g4.order 1, g4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y5.order 3, y5.order 2, y5.order 1, y5.order 0, y5.order 4]

set_option maxHeartbeats 2100000 in
-- A singleton pointing across a gap toward a triple.
theorem blockThreeEnd {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v4 : G.degree (r 4) = 5)
    (v6 : G.degree (r 6) = 5) (v3 : G.degree (r 3) = 7)
    (m4 : Bump G (r 4) (r 3)) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 7) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l2, t2, s2⟩ := spoke geo v2 (row.order 1) (row.order 2)
  have e2 : l2 = t1 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst l2
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  obtain ⟨u3, w3, g3⟩ := Junction.bridge geo v3 s2 s4
  have d4 := left_tip geo (show 6 ≤ G.degree h by omega) s4 m4
  obtain ⟨a4, y4⟩ := onLeft geo d4 s4 (g3.order 4)
  refine no ThreeEnd.contract (z :=
    ![h, r 0, r 1, r 2, r 4, r 6, r 3, l4, l0, t0, t1,
      t2, u3, w3, a4, t4, r 5, l6, t6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 8 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v4, v6, v3, d4]
  intro j u
  change Fin 8 at j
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
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [g3.order 6, g3.order 5, g3.order 4, g3.order 3, g3.order 2,
        g3.order 1, g3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y4.order 3, y4.order 2, y4.order 1, y4.order 0, y4.order 4]

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
