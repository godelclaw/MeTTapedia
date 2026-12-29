import MettapediaFourColor.StraightCoinPrivate
import MettapediaFourColor.LocalPortWideRimAdjacentFive
import MettapediaFourColor.LocalPortWideRimAdjacentSix

/-!
# Overlapping private pentagon rims
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

include geo
set_option maxHeartbeats 4400000 in
-- Check all turns of the two outer rows in each possible degree case.
/-- If both incident fives are private, the outer two sites are sixes
and the middle one has just two possible degrees. -/
theorem adjacentBlocked {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (safe : Guards R) (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 6) (v1 : G.degree (r 1) = 6)
    (p : station G (r 2) = soleFive) (q : station G (r 3) = soleFive)
    (v4 : G.degree (r 4) = 6) (v5 : G.degree (r 5) = 6) : False := by
  have v2 := (sole_iff.mp p).1
  have v3 := (sole_iff.mp q).1
  obtain ⟨l3, m3, u3, s3⟩ := nextSix geo v0 (row.order 6) (row.order 0)
  obtain ⟨l4, m4, u4, s4⟩ := nextSix geo v1 (row.order 0) (row.order 1)
  have samel4 : l4 = u3 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 4))
  subst l4
  obtain ⟨l1, u1, s1⟩ := spoke geo v2 (row.order 1) (row.order 2)
  have samel1 : l1 = u4 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s4.order 4))
  subst l1
  obtain ⟨l2, u2, s2⟩ := spoke geo v3 (row.order 2) (row.order 3)
  have samel2 : l2 = u1 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst l2
  obtain ⟨l5, m5, u5, s5⟩ := nextSix geo v4 (row.order 3) (row.order 4)
  have samel5 : l5 = u2 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst l5
  obtain ⟨l6, m6, u6, s6⟩ := nextSix geo v5 (row.order 4) (row.order 5)
  have samel6 : l6 = u5 :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s5.order 4))
  subst l6
  obtain ⟨left, right, centre | centre⟩ := private_pair geo safe (by omega) p q s1 s2
  · obtain ⟨l9, m9, u9, s9⟩ := nextSix geo left (s1.order 1) (s1.order 2)
    have samel9 : l9 = m4 :=
      corner_left_unique (s9.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
    subst l9
    obtain ⟨l8, u8, s8⟩ := spoke geo centre (s1.order 2) (s1.order 3)
    have samel8 : l8 = u9 :=
      corner_left_unique (s8.order 1) (Corner.rotate _ geo.triangular (s9.order 4))
    subst l8
    have sameu8 : u8 = u2 :=
      distinct_next R (s8.order 3)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s2.order 2)))
    subst u8
    obtain ⟨l7, m7, u7, s7⟩ := nextSix geo right (s2.order 2) (s2.order 3)
    have samel7 : l7 = u9 :=
      corner_left_unique (s7.order 1) (Corner.rotate _ geo.triangular (s8.order 2))
    subst l7
    have sameu7 : u7 = m5 :=
      distinct_next R (s7.order 4)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s5.order 2)))
    subst u7
    refine no RimAdjacentFive.contract (z :=
      ![h, r 2, r 3, r 0, r 1, r 4, r 5, u2, u1, u4, l3, m3, u3, m4, m9, u9, m7, m5, u5, m6, u6,
        r 6]) ⟨?_, ?_⟩
    · intro j
      change Fin 10 at j
      fin_cases j
      exacts [dh, v2, v3, v0, v1, v4, v5, right, centre, left]
    intro j u
    change Fin 10 at j
    fin_cases j
    · change Fin 7 at u
      fin_cases u
      exacts [row.order 1, row.order 0, row.order 6, row.order 5, row.order 4, row.order 3,
        row.order 2]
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
    · change Fin 6 at u
      fin_cases u
      exacts [s5.order 5, s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s6.order 5, s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s7.order 5, s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
    · change Fin 5 at u
      fin_cases u
      exacts [s8.order 4, s8.order 3, s8.order 2, s8.order 1, s8.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s9.order 5, s9.order 4, s9.order 3, s9.order 2, s9.order 1, s9.order 0]
  · obtain ⟨l9, m9, u9, s9⟩ := nextSix geo left (s1.order 1) (s1.order 2)
    have samel9 : l9 = m4 :=
      corner_left_unique (s9.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
    subst l9
    obtain ⟨l8, m8, u8, s8⟩ := nextSix geo centre (s1.order 2) (s1.order 3)
    have samel8 : l8 = u9 :=
      corner_left_unique (s8.order 1) (Corner.rotate _ geo.triangular (s9.order 4))
    subst l8
    have sameu8 : u8 = u2 :=
      distinct_next R (s8.order 4)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s2.order 2)))
    subst u8
    obtain ⟨l7, m7, u7, s7⟩ := nextSix geo right (s2.order 2) (s2.order 3)
    have samel7 : l7 = m8 :=
      corner_left_unique (s7.order 1) (Corner.rotate _ geo.triangular (s8.order 3))
    subst l7
    have sameu7 : u7 = m5 :=
      distinct_next R (s7.order 4)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s5.order 2)))
    subst u7
    refine no RimAdjacentSix.contract (z :=
      ![h, r 2, r 3, r 0, r 1, r 4, r 5, u2, u1, u4, l3, m3, u3, m4, m9, u9, m8, m7, m5, u5, m6, u6,
        r 6]) ⟨?_, ?_⟩
    · intro j
      change Fin 10 at j
      fin_cases j
      exacts [dh, v2, v3, v0, v1, v4, v5, right, centre, left]
    intro j u
    change Fin 10 at j
    fin_cases j
    · change Fin 7 at u
      fin_cases u
      exacts [row.order 1, row.order 0, row.order 6, row.order 5, row.order 4, row.order 3,
        row.order 2]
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
    · change Fin 6 at u
      fin_cases u
      exacts [s5.order 5, s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s6.order 5, s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s7.order 5, s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s8.order 5, s8.order 4, s8.order 3, s8.order 2, s8.order 1, s8.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s9.order 5, s9.order 4, s9.order 3, s9.order 2, s9.order 1, s9.order 0]

end
end FourColor.Augment.Local.Straight.Surround.Pay
