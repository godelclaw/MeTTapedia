import MettapediaFourColor.StraightBranchAxisArm
import MettapediaFourColor.LocalPortWideTine
import MettapediaFourColor.LocalPortWideLadder
import MettapediaFourColor.LocalPortWideCrossbar

/-!
# Excluding congested transfers at a seven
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
-- A pair with a common five facing a tip on a seven.
theorem blockTine {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v2 : G.degree (r 2) = 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) = 5)
    (v1 : G.degree (r 1) = 7) (m4 : Bump G (r 4) (r 5))
    (m0 : Bump G (r 0) (r 1)) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 6) (row.order 0)
  obtain ⟨l2, t2, s2⟩ := spoke geo v2 (row.order 1) (row.order 2)
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  obtain ⟨l5, t5, s5⟩ := spoke geo v5 (row.order 4) (row.order 5)
  have e5 : l5 = t4 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
  subst l5
  have d4 := right_tip geo (show 6 ≤ G.degree h by omega) s4 m4
  obtain ⟨a4, y4⟩ := onRight geo d4 s4 (s5.order 2)
  obtain ⟨u1, w1, g1⟩ := Junction.bridge geo v1 s0 s2
  have d0 := right_tip geo (show 6 ≤ G.degree h by omega) s0 m0
  obtain ⟨a0, y0⟩ := onRight geo d0 s0 (g1.order 2)
  refine no Tine.contract (z :=
    ![h, r 0, r 2, r 4, r 5, t4, r 1, t0, l0, a0, u1,
      w1, l2, t2, r 3, l4, a4, t5, r 6]) ⟨?_, ?_⟩
  · intro j
    change Fin 8 at j
    fin_cases j
    exacts [dh, v0, v2, v4, v5, d4, v1, d0]
  intro j u
  change Fin 8 at j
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
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y4.order 4, y4.order 3, y4.order 2, y4.order 1, y4.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [g1.order 6, g1.order 5, g1.order 4, g1.order 3, g1.order 2,
        g1.order 1, g1.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y0.order 4, y0.order 3, y0.order 2, y0.order 1, y0.order 0]

set_option maxHeartbeats 2100000 in
-- Two tips on an eight facing a triple on a seven.
theorem blockLadder {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v4 : G.degree (r 4) = 5)
    (v3 : G.degree (r 3) = 8) (m2 : Bump G (r 2) (r 3))
    (m4 : Bump G (r 4) (r 3)) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 6) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l2, t2, s2⟩ := spoke geo v2 (row.order 1) (row.order 2)
  have e2 : l2 = t1 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst l2
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  obtain ⟨u3, w3, z3, g3⟩ := bridgeEight geo v3 s2 s4
  have d2 := right_tip geo (show 6 ≤ G.degree h by omega) s2 m2
  obtain ⟨a2, y2⟩ := onRight geo d2 s2 (g3.order 2)
  have d4 := left_tip geo (show 6 ≤ G.degree h by omega) s4 m4
  obtain ⟨a4, y4⟩ := onLeft geo d4 s4 (g3.order 5)
  refine no Ladder.contract (z :=
    ![h, r 0, r 1, r 2, r 4, r 3, t2, l4, l0, t0, t1,
      a2, u3, w3, z3, a4, t4, r 5, r 6]) ⟨?_, ?_⟩
  · intro j
    change Fin 8 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v4, v3, d2, d4]
  intro j u
  change Fin 8 at j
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
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 8 at u
    fin_cases u
    exacts [g3.order 7, g3.order 6, g3.order 5, g3.order 4, g3.order 3,
        g3.order 2, g3.order 1, g3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y2.order 4, y2.order 3, y2.order 2, y2.order 1, y2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y4.order 3, y4.order 2, y4.order 1, y4.order 0, y4.order 4]

set_option maxHeartbeats 2100000 in
-- One arm on a seven and two on the next eight.
theorem blockCrossbar {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v2 : G.degree (r 2) = 5)
    (v4 : G.degree (r 4) = 5) (v1 : G.degree (r 1) = 7)
    (v3 : G.degree (r 3) = 8) (m0 : Bump G (r 0) (r 1))
    (m2 : Bump G (r 2) (r 3)) (m4 : Bump G (r 4) (r 3)) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 6) (row.order 0)
  obtain ⟨l2, t2, s2⟩ := spoke geo v2 (row.order 1) (row.order 2)
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  obtain ⟨u1, w1, g1⟩ := Junction.bridge geo v1 s0 s2
  obtain ⟨u3, w3, z3, g3⟩ := bridgeEight geo v3 s2 s4
  have d0 := right_tip geo (show 6 ≤ G.degree h by omega) s0 m0
  obtain ⟨a0, y0⟩ := onRight geo d0 s0 (g1.order 2)
  have d2 := right_tip geo (show 6 ≤ G.degree h by omega) s2 m2
  obtain ⟨a2, y2⟩ := onRight geo d2 s2 (g3.order 2)
  have d4 := left_tip geo (show 6 ≤ G.degree h by omega) s4 m4
  obtain ⟨a4, y4⟩ := onLeft geo d4 s4 (g3.order 5)
  refine no Crossbar.contract (z :=
    ![h, r 0, r 2, r 4, r 1, r 3, t0, t2, l4, l0, a0,
      u1, w1, l2, a2, u3, w3, z3, a4, t4, r 5, r 6]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [dh, v0, v2, v4, v1, v3, d0, d2, d4]
  intro j u
  change Fin 9 at j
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
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 7 at u
    fin_cases u
    exacts [g1.order 6, g1.order 5, g1.order 4, g1.order 3, g1.order 2,
        g1.order 1, g1.order 0]
  · change Fin 8 at u
    fin_cases u
    exacts [g3.order 7, g3.order 6, g3.order 5, g3.order 4, g3.order 3,
        g3.order 2, g3.order 1, g3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y0.order 4, y0.order 3, y0.order 2, y0.order 1, y0.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y2.order 4, y2.order 3, y2.order 2, y2.order 1, y2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y4.order 3, y4.order 2, y4.order 1, y4.order 0, y4.order 4]

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
