import MettapediaFourColor.StraightCoinPrivate
import MettapediaFourColor.LocalPortWideRimApartFiveFive
import MettapediaFourColor.LocalPortWideRimApartFiveSix
import MettapediaFourColor.LocalPortWideRimApartSixFive
import MettapediaFourColor.LocalPortWideRimApartSixSix

/-!
# Two sites outside the central five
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

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

include geo
set_option maxHeartbeats 4400000 in
-- Check all turns of the two outer rows in each possible degree case.
/-- The internal five of this row sees a second large vertex.
Otherwise each of its two outer sites is a five or a six. -/
theorem apartBlocked {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (no : Wide.Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 6)
    (v2 : G.degree (r 2) = 6) (p : station G (r 3) = soleFive)
    (v4 : G.degree (r 4) = 6) (v5 : G.degree (r 5) = 6) : False := by
  have v3 := (sole_iff.mp p).1
  obtain ⟨l1, u1, s1⟩ := spoke geo v0 (row.order 6) (row.order 0)
  obtain ⟨l3, m3, u3, s3⟩ := nextSix geo v1 (row.order 0) (row.order 1)
  have samel3 : l3 = u1 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst l3
  obtain ⟨l4, m4, u4, s4⟩ := nextSix geo v2 (row.order 1) (row.order 2)
  have samel4 : l4 = u3 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 4))
  subst l4
  obtain ⟨l2, u2, s2⟩ := spoke geo v3 (row.order 2) (row.order 3)
  have samel2 : l2 = u4 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s4.order 4))
  subst l2
  obtain ⟨l5, m5, u5, s5⟩ := nextSix geo v4 (row.order 3) (row.order 4)
  have samel5 : l5 = u2 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst l5
  obtain ⟨l6, m6, u6, s6⟩ := nextSix geo v5 (row.order 4) (row.order 5)
  have samel6 : l6 = u5 :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s5.order 4))
  subst l6
  obtain ⟨lo, hi⟩ := private_low p (by omega) s2
  have l := geo.minimum_degree u4
  have t := geo.minimum_degree u2
  have dl : G.degree u4 = 5 ∨ G.degree u4 = 6 := by omega
  have dr : G.degree u2 = 5 ∨ G.degree u2 = 6 := by omega
  rcases dl with left | left <;> rcases dr with right | right
  · obtain ⟨l7, u7, s7⟩ := spoke geo right (s2.order 2) (s2.order 3)
    have sameu7 : u7 = m5 :=
      distinct_next R (s7.order 3)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s5.order 2)))
    subst u7
    obtain ⟨l8, u8, s8⟩ := spoke geo left (s2.order 1) (s2.order 2)
    have samel8 : l8 = m4 :=
      corner_left_unique (s8.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
    subst l8
    have sameu8 : u8 = l7 :=
      distinct_next R (s8.order 3)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s7.order 1)))
    subst u8
    refine no RimApartFiveFive.contract (z :=
      ![h, r 0, r 3, r 1, r 2, r 4, r 5, u2, u4, l1, u1, m3, u3, m4,
        l7, m5, u5, m6, u6,
        r 6]) ⟨?_, ?_⟩
    · intro j
      change Fin 9 at j
      fin_cases j
      exacts [dh, v0, v3, v1, v2, v4, v5, right, left]
    intro j u
    change Fin 9 at j
    fin_cases j
    · change Fin 7 at u
      fin_cases u
      exacts [row.order 6, row.order 5, row.order 4, row.order 3, row.order 2, row.order 1,
        row.order 0]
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
    · change Fin 5 at u
      fin_cases u
      exacts [s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
    · change Fin 5 at u
      fin_cases u
      exacts [s8.order 4, s8.order 3, s8.order 2, s8.order 1, s8.order 0]
  · obtain ⟨l7, m7, u7, s7⟩ := nextSix geo right (s2.order 2) (s2.order 3)
    have sameu7 : u7 = m5 :=
      distinct_next R (s7.order 4)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s5.order 2)))
    subst u7
    obtain ⟨l8, u8, s8⟩ := spoke geo left (s2.order 1) (s2.order 2)
    have samel8 : l8 = m4 :=
      corner_left_unique (s8.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
    subst l8
    have sameu8 : u8 = l7 :=
      distinct_next R (s8.order 3)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s7.order 1)))
    subst u8
    refine no RimApartFiveSix.contract (z :=
      ![h, r 0, r 3, r 1, r 2, r 4, r 5, u2, u4, l1, u1, m3, u3, m4, l7, m7, m5, u5, m6, u6,
        r 6]) ⟨?_, ?_⟩
    · intro j
      change Fin 9 at j
      fin_cases j
      exacts [dh, v0, v3, v1, v2, v4, v5, right, left]
    intro j u
    change Fin 9 at j
    fin_cases j
    · change Fin 7 at u
      fin_cases u
      exacts [row.order 6, row.order 5, row.order 4, row.order 3, row.order 2, row.order 1,
        row.order 0]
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
  · obtain ⟨l7, u7, s7⟩ := spoke geo right (s2.order 2) (s2.order 3)
    have sameu7 : u7 = m5 :=
      distinct_next R (s7.order 3)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s5.order 2)))
    subst u7
    obtain ⟨l8, m8, u8, s8⟩ := nextSix geo left (s2.order 1) (s2.order 2)
    have samel8 : l8 = m4 :=
      corner_left_unique (s8.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
    subst l8
    have sameu8 : u8 = l7 :=
      distinct_next R (s8.order 4)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s7.order 1)))
    subst u8
    refine no RimApartSixFive.contract (z :=
      ![h, r 0, r 3, r 1, r 2, r 4, r 5, u2, u4, l1, u1, m3, u3, m4, m8, l7, m5, u5, m6, u6,
        r 6]) ⟨?_, ?_⟩
    · intro j
      change Fin 9 at j
      fin_cases j
      exacts [dh, v0, v3, v1, v2, v4, v5, right, left]
    intro j u
    change Fin 9 at j
    fin_cases j
    · change Fin 7 at u
      fin_cases u
      exacts [row.order 6, row.order 5, row.order 4, row.order 3, row.order 2, row.order 1,
        row.order 0]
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
    · change Fin 5 at u
      fin_cases u
      exacts [s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
    · change Fin 6 at u
      fin_cases u
      exacts [s8.order 5, s8.order 4, s8.order 3, s8.order 2, s8.order 1, s8.order 0]
  · obtain ⟨l7, m7, u7, s7⟩ := nextSix geo right (s2.order 2) (s2.order 3)
    have sameu7 : u7 = m5 :=
      distinct_next R (s7.order 4)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s5.order 2)))
    subst u7
    obtain ⟨l8, m8, u8, s8⟩ := nextSix geo left (s2.order 1) (s2.order 2)
    have samel8 : l8 = m4 :=
      corner_left_unique (s8.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
    subst l8
    have sameu8 : u8 = l7 :=
      distinct_next R (s8.order 4)
        (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s7.order 1)))
    subst u8
    refine no RimApartSixSix.contract (z :=
      ![h, r 0, r 3, r 1, r 2, r 4, r 5, u2, u4, l1, u1, m3, u3, m4, m8, l7, m7, m5, u5, m6, u6,
        r 6]) ⟨?_, ?_⟩
    · intro j
      change Fin 9 at j
      fin_cases j
      exacts [dh, v0, v3, v1, v2, v4, v5, right, left]
    intro j u
    change Fin 9 at j
    fin_cases j
    · change Fin 7 at u
      fin_cases u
      exacts [row.order 6, row.order 5, row.order 4, row.order 3, row.order 2, row.order 1,
        row.order 0]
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

end
end FourColor.Augment.Local.Straight.Surround.Pay
