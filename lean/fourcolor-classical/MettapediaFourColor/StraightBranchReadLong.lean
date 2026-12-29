import MettapediaFourColor.StraightBranchWide
import MettapediaFourColor.LocalPortWideFiveRun
import MettapediaFourColor.LocalPortWideSixRun

/-!
# Five consecutive pentagons on an eight or six on a nine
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
-- Five successive pentagons on an octagon.
theorem readFiveRun {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) :
    ∃ z, Chart FiveRun.frame R z ∧ z (FiveRun.frame.base (0 : Fin 6)) = h := by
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
  obtain ⟨l4, t4, s4⟩ := spoke geo v4 (row.order 3) (row.order 4)
  have e4 : l4 = t3 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst l4
  refine ⟨
    ![h, r 0, r 1, r 2, r 3, r 4, l0, t0, t1, t2, t3,
      t4, r 5, r 6, r 7], ⟨?_, ?_⟩, rfl⟩
  · intro j
    change Fin 6 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v4]
  intro j u
  change Fin 6 at j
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
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]

theorem blockFiveRun {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) : False := by
  obtain ⟨_,chart,_⟩ := readFiveRun geo dh row v0 v1 v2 v3 v4
  exact no FiveRun.contract chart

set_option maxHeartbeats 1500000 in
-- Six successive pentagons on a nonagon.
theorem readSixRun {r : Fin 9 → W} (dh : G.degree h = 9) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) = 5) :
    ∃ z, Chart SixRun.frame R z ∧ z (SixRun.frame.base (0 : Fin 7)) = h := by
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
  obtain ⟨l5, t5, s5⟩ := spoke geo v5 (row.order 4) (row.order 5)
  have e5 : l5 = t4 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
  subst l5
  refine ⟨
    ![h, r 0, r 1, r 2, r 3, r 4, r 5, l0, t0, t1, t2,
      t3, t4, t5, r 6, r 7, r 8], ⟨?_, ?_⟩, rfl⟩
  · intro j
    change Fin 7 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v4, v5]
  intro j u
  change Fin 7 at j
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
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]

theorem blockSixRun {r : Fin 9 → W} (dh : G.degree h = 9) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) = 5) : False := by
  obtain ⟨_,chart,_⟩ := readSixRun geo dh row v0 v1 v2 v3 v4 v5
  exact no SixRun.contract chart

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
