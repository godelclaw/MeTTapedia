import MettapediaFourColor.StraightBranchWide
import MettapediaFourColor.LocalPortWideTrailing
import MettapediaFourColor.LocalPortWideInward
import MettapediaFourColor.LocalPortWideOutward

/-!
# Five pentagons on an eight in three runs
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

namespace Wide
variable [Finite W]
include geo

set_option maxHeartbeats 1500000 in
-- A triple pointing toward two singletons.
theorem blockTrailing {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v4 : G.degree (r 4) = 5)
    (v6 : G.degree (r 6) = 5) (m0 : Aim G (r 0) (r 7)) : False := by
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
  obtain ⟨u7, w7, g7⟩ := Junction.bridge geo m0.1 s6 s0
  have d0 := left_tip geo (show 8 ≤ G.degree h by omega) s0 m0.2
  obtain ⟨a0, y0⟩ := onLeft geo d0 s0 (g7.order 4)
  refine no Trailing.contract (z :=
    ![h, r 0, r 1, r 2, r 4, r 6, r 7, l0, a0, t0, t1,
      t2, r 3, l4, t4, r 5, l6, t6, u7, w7]) ⟨?_, ?_⟩
  · intro j
    change Fin 8 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v4, v6, m0.1, d0]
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
    exacts [g7.order 6, g7.order 5, g7.order 4, g7.order 3, g7.order 2,
        g7.order 1, g7.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y0.order 3, y0.order 2, y0.order 1, y0.order 0, y0.order 4]

set_option maxHeartbeats 1500000 in
-- Two pairs pointing into the same gap.
theorem blockInward {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v3 : G.degree (r 3) = 5) (v4 : G.degree (r 4) = 5)
    (v6 : G.degree (r 6) = 5) (m1 : Aim G (r 1) (r 2))
    (m3 : Aim G (r 3) (r 2)) : False := by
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
  obtain ⟨u2, w2, g2⟩ := Junction.bridge geo m1.1 s1 s3
  have d1 := right_tip geo (show 8 ≤ G.degree h by omega) s1 m1.2
  obtain ⟨a1, y1⟩ := onRight geo d1 s1 (g2.order 2)
  have d3 := left_tip geo (show 8 ≤ G.degree h by omega) s3 m3.2
  obtain ⟨a3, y3⟩ := onLeft geo d3 s3 (g2.order 4)
  refine no Inward.contract (z :=
    ![h, r 0, r 1, r 3, r 4, r 6, r 2, t1, l3, l0, t0,
      a1, u2, w2, a3, t3, t4, r 5, l6, t6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [dh, v0, v1, v3, v4, v6, m1.1, d1, d3]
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
  · change Fin 7 at u
    fin_cases u
    exacts [g2.order 6, g2.order 5, g2.order 4, g2.order 3, g2.order 2,
        g2.order 1, g2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y1.order 4, y1.order 3, y1.order 2, y1.order 1, y1.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y3.order 3, y3.order 2, y3.order 1, y3.order 0, y3.order 4]

set_option maxHeartbeats 1500000 in
-- Two pairs pointing away from each other.
theorem blockOutward {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v3 : G.degree (r 3) = 5) (v4 : G.degree (r 4) = 5)
    (v6 : G.degree (r 6) = 5) (m0 : Aim G (r 0) (r 7))
    (m4 : Aim G (r 4) (r 5)) : False := by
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
  obtain ⟨u7, w7, g7⟩ := Junction.bridge geo m0.1 s6 s0
  obtain ⟨u5, w5, g5⟩ := Junction.bridge geo m4.1 s4 s6
  have d0 := left_tip geo (show 8 ≤ G.degree h by omega) s0 m0.2
  obtain ⟨a0, y0⟩ := onLeft geo d0 s0 (g7.order 4)
  have d4 := right_tip geo (show 8 ≤ G.degree h by omega) s4 m4.2
  obtain ⟨a4, y4⟩ := onRight geo d4 s4 (g5.order 2)
  refine no Outward.contract (z :=
    ![h, r 0, r 1, r 3, r 4, r 6, r 7, r 5, l0, t4, a0,
      t0, t1, r 2, l3, t3, a4, u5, w5, l6, t6, u7,
      w7]) ⟨?_, ?_⟩
  · intro j
    change Fin 10 at j
    fin_cases j
    exacts [dh, v0, v1, v3, v4, v6, m0.1, m4.1, d0, d4]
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
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [g7.order 6, g7.order 5, g7.order 4, g7.order 3, g7.order 2,
        g7.order 1, g7.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [g5.order 6, g5.order 5, g5.order 4, g5.order 3, g5.order 2,
        g5.order 1, g5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y0.order 3, y0.order 2, y0.order 1, y0.order 0, y0.order 4]
  · change Fin 5 at u
    fin_cases u
    exacts [y4.order 4, y4.order 3, y4.order 2, y4.order 1, y4.order 0]

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
