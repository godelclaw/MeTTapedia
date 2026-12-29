import MettapediaFourColor.StraightBranchWide
import MettapediaFourColor.LocalPortWideQuartet
import MettapediaFourColor.LocalPortWideDuo
import MettapediaFourColor.LocalPortWideTwinTriples

/-!
# Six pentagons on an eight in two runs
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
-- Four and two with an arm on the longer run.
theorem blockQuartet {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v5 : G.degree (r 5) = 5) (v6 : G.degree (r 6) = 5)
    (m0 : Aim G (r 0) (r 7)) : False := by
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
  obtain ⟨u7, w7, g7⟩ := Junction.bridge geo m0.1 s6 s0
  have d0 := left_tip geo (show 8 ≤ G.degree h by omega) s0 m0.2
  obtain ⟨a0, y0⟩ := onLeft geo d0 s0 (g7.order 4)
  refine no Quartet.contract (z :=
    ![h, r 0, r 1, r 2, r 3, r 5, r 6, r 7, l0, a0, t0,
      t1, t2, t3, r 4, l5, t5, t6, u7, w7]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v5, v6, m0.1, d0]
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
  · change Fin 7 at u
    fin_cases u
    exacts [g7.order 6, g7.order 5, g7.order 4, g7.order 3, g7.order 2,
        g7.order 1, g7.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y0.order 3, y0.order 2, y0.order 1, y0.order 0, y0.order 4]

set_option maxHeartbeats 1500000 in
-- Four and two with an arm on the shorter run.
theorem readDuo {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v5 : G.degree (r 5) = 5) (v6 : G.degree (r 6) = 5)
    (m5 : Aim G (r 5) (r 4)) :
    ∃ z, Chart Duo.frame R z ∧ z (Duo.frame.base (0 : Fin 9)) = h := by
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
  obtain ⟨u4, w4, g4⟩ := Junction.bridge geo m5.1 s3 s5
  have d5 := left_tip geo (show 8 ≤ G.degree h by omega) s5 m5.2
  obtain ⟨a5, y5⟩ := onLeft geo d5 s5 (g4.order 4)
  refine ⟨
    ![h, r 0, r 1, r 2, r 3, r 5, r 6, r 4, l5, l0, t0,
      t1, t2, t3, u4, w4, a5, t5, t6, r 7], ⟨?_, ?_⟩, rfl⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v5, v6, m5.1, d5]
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
  · change Fin 7 at u
    fin_cases u
    exacts [g4.order 6, g4.order 5, g4.order 4, g4.order 3, g4.order 2,
        g4.order 1, g4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [y5.order 3, y5.order 2, y5.order 1, y5.order 0, y5.order 4]

theorem blockDuo {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v5 : G.degree (r 5) = 5) (v6 : G.degree (r 6) = 5)
    (m5 : Aim G (r 5) (r 4)) : False := by
  obtain ⟨_,chart,_⟩ := readDuo geo dh row v0 v1 v2 v3 v5 v6 m5
  exact no Duo.contract chart

set_option maxHeartbeats 1500000 in
-- Two triples across an octagon.
theorem blockTwinTriples {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v4 : G.degree (r 4) = 5)
    (v5 : G.degree (r 5) = 5) (v6 : G.degree (r 6) = 5) : False := by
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
  obtain ⟨l5, t5, s5⟩ := spoke geo v5 (row.order 4) (row.order 5)
  have e5 : l5 = t4 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
  subst l5
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  have e6 : l6 = t5 :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s5.order 3))
  subst l6
  refine no TwinTriples.contract (z :=
    ![h, r 0, r 1, r 2, r 4, r 5, r 6, l0, t0, t1, t2,
      r 3, l4, t4, t5, t6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 7 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v4, v5, v6]
  intro j u
  change Fin 7 at j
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
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
