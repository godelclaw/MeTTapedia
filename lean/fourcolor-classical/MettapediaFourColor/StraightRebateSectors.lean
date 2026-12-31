import MettapediaFourColor.StraightCoinPrivate
import MettapediaFourColor.LocalPortTwinLowTurn
import MettapediaFourColor.LocalPortFiveEight
import MettapediaFourColor.LocalPortFiveHook

/-!
# Reading short sectors with one or two hexagons
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

include geo

set_option maxHeartbeats 2600000 in
-- Read each interior rotation and identify the common outer tips.
theorem twinLowTurn {r : Fin 7 → W} (dh : G.degree v = 7)
    (s0 : RimAt R v r) (no : ClosedFree R)
    (d1 : G.degree (r 0) = 5) (d2 : G.degree (r 1) = 5)
    (d3 : G.degree (r 2) = 6) (d4 : G.degree (r 3) = 6)
    (d5 : G.degree (r 4) = 5) : False := by
  obtain ⟨b6, b7, s1⟩ := Junction.spoke geo d1 (s0.order 6) (s0.order 0)
  obtain ⟨b7', b8, s2⟩ := Junction.spoke geo d2 (s0.order 0) (s0.order 1)
  have same2 : b7' = b7 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst b7'
  obtain ⟨b8', b9, b10, s3⟩ := nextSix geo d3 (s0.order 1) (s0.order 2)
  have same3 : b8' = b8 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst b8'
  obtain ⟨b10', b11, b12, s4⟩ := nextSix geo d4 (s0.order 2) (s0.order 3)
  have same4 : b10' = b10 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 4))
  subst b10'
  obtain ⟨b12', b13, s5⟩ := Junction.spoke geo d5 (s0.order 3) (s0.order 4)
  have same5 : b12' = b12 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s4.order 4))
  subst b12'
  refine no TwinLowTurn.free (z :=
    ![v, r 0, r 1, r 2, r 3, r 4, b6, b7, b8, b9, b10, b11, b12, b13, r 5, r 6]) ⟨?_, ?_⟩
  · intro j
    change Fin 6 at j
    fin_cases j
    exacts [dh, d1, d2, d3, d4, d5]
  intro j u
  change Fin 6 at j
  fin_cases j
  · change Fin 7 at u
    fin_cases u
    exacts [s0.order 6, s0.order 5, s0.order 4, s0.order 3, s0.order 2,
      s0.order 1, s0.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s1.order 4, s1.order 3, s1.order 2, s1.order 1, s1.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 6 at u
    fin_cases u
    exacts [s3.order 5, s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 6 at u
    fin_cases u
    exacts [s4.order 5, s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]

set_option maxHeartbeats 2600000 in
-- Read each interior rotation and identify the common outer tips.
theorem fiveEight {r : Fin 8 → W} (dh : G.degree v = 8)
    (s0 : RimAt R v r) (no : ClosedFree R)
    (d1 : G.degree (r 0) = 5) (d2 : G.degree (r 1) = 5)
    (d3 : G.degree (r 2) = 5) (d4 : G.degree (r 3) = 5)
    (d5 : G.degree (r 4) = 5) : False := by
  obtain ⟨b6, b7, s1⟩ := Junction.spoke geo d1 (s0.order 7) (s0.order 0)
  obtain ⟨b7', b8, s2⟩ := Junction.spoke geo d2 (s0.order 0) (s0.order 1)
  have same2 : b7' = b7 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst b7'
  obtain ⟨b8', b9, s3⟩ := Junction.spoke geo d3 (s0.order 1) (s0.order 2)
  have same3 : b8' = b8 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst b8'
  obtain ⟨b9', b10, s4⟩ := Junction.spoke geo d4 (s0.order 2) (s0.order 3)
  have same4 : b9' = b9 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst b9'
  obtain ⟨b10', b11, s5⟩ := Junction.spoke geo d5 (s0.order 3) (s0.order 4)
  have same5 : b10' = b10 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
  subst b10'
  refine no FiveEight.free (z :=
    ![v, r 0, r 1, r 2, r 3, r 4, b6, b7, b8, b9, b10, b11, r 5, r 6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 6 at j
    fin_cases j
    exacts [dh, d1, d2, d3, d4, d5]
  intro j u
  change Fin 6 at j
  fin_cases j
  · change Fin 8 at u
    fin_cases u
    exacts [s0.order 7, s0.order 6, s0.order 5, s0.order 4, s0.order 3, s0.order 2,
      s0.order 1, s0.order 0]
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

set_option maxHeartbeats 2600000 in
-- Read each interior rotation and identify the common outer tips.
theorem fiveHook {r : Fin 8 → W} (dh : G.degree v = 8)
    (s0 : RimAt R v r) (no : ClosedFree R)
    (d1 : G.degree (r 0) = 5) (d2 : G.degree (r 1) = 5)
    (d3 : G.degree (r 2) = 5) (d4 : G.degree (r 3) = 5)
    (d5 : G.degree (r 4) = 6) (d6 : G.degree (r 5) = 5) : False := by
  obtain ⟨b7, b8, s1⟩ := Junction.spoke geo d1 (s0.order 7) (s0.order 0)
  obtain ⟨b8', b9, s2⟩ := Junction.spoke geo d2 (s0.order 0) (s0.order 1)
  have same2 : b8' = b8 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst b8'
  obtain ⟨b9', b10, s3⟩ := Junction.spoke geo d3 (s0.order 1) (s0.order 2)
  have same3 : b9' = b9 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst b9'
  obtain ⟨b10', b11, s4⟩ := Junction.spoke geo d4 (s0.order 2) (s0.order 3)
  have same4 : b10' = b10 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst b10'
  obtain ⟨b11', b12, b13, s5⟩ := nextSix geo d5 (s0.order 3) (s0.order 4)
  have same5 : b11' = b11 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
  subst b11'
  obtain ⟨b13', b14, s6⟩ := Junction.spoke geo d6 (s0.order 4) (s0.order 5)
  have same6 : b13' = b13 :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s5.order 4))
  subst b13'
  refine no FiveHook.free (z :=
    ![v, r 0, r 1, r 2, r 3, r 4, r 5, b7, b8, b9, b10, b11, b12, b13, b14, r 6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 7 at j
    fin_cases j
    exacts [dh, d1, d2, d3, d4, d5, d6]
  intro j u
  change Fin 7 at j
  fin_cases j
  · change Fin 8 at u
    fin_cases u
    exacts [s0.order 7, s0.order 6, s0.order 5, s0.order 4, s0.order 3, s0.order 2,
      s0.order 1, s0.order 0]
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
  · change Fin 6 at u
    fin_cases u
    exacts [s5.order 5, s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
