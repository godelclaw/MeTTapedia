import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceTable

/-!
# Twelve square equations force a complete fixed-point face
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

set_option maxHeartbeats 3200000 in
theorem force (u : Point → Bool) (start : u 0 = true)
    (s0 : Pairs (u 0) (u 6) (u 1) (u 7))
    (s3 : Pairs (u 8) (u 14) (u 9) (u 15))
    (s4 : Pairs (u 10) (u 20) (u 11) (u 21))
    (s5 : Pairs (u 16) (u 22) (u 17) (u 23))
    (s6 : Pairs (u 0) (u 14) (u 5) (u 16))
    (s7 : Pairs (u 1) (u 20) (u 3) (u 22))
    (s8 : Pairs (u 2) (u 8) (u 4) (u 10))
    (s9 : Pairs (u 6) (u 12) (u 11) (u 17))
    (s12 : Pairs (u 0) (u 21) (u 2) (u 23))
    (s13 : Pairs (u 1) (u 15) (u 4) (u 17))
    (s14 : Pairs (u 3) (u 9) (u 5) (u 11))
    (s15 : Pairs (u 6) (u 19) (u 8) (u 22)) :
    (u 3 = true ∧ u 4 = true ∧ u 1 = true ∧ u 2 = true ∧ u 5 = true) ∨
    (u 15 = true ∧ u 20 = true ∧ u 1 = true ∧ u 14 = true ∧ u 21 = true) ∨
    (u 11 = true ∧ u 19 = true ∧ u 5 = true ∧ u 6 = true ∧ u 21 = true) ∨
    (u 8 = true ∧ u 12 = true ∧ u 2 = true ∧ u 6 = true ∧ u 14 = true) := by
  unfold Pairs at *
  grind (splits := 25) only

theorem upper : Suffices chosen := by
  intro u start ok
  have f := force u start
    (ok 0 (by decide))
    (ok 3 (by decide))
    (ok 4 (by decide))
    (ok 5 (by decide))
    (ok 6 (by decide))
    (ok 7 (by decide))
    (ok 8 (by decide))
    (ok 9 (by decide))
    (ok 12 (by decide))
    (ok 13 (by decide))
    (ok 14 (by decide))
    (ok 15 (by decide))
  rcases f with f|f|f|f
  · exact ⟨0,start,f⟩
  · exact ⟨1,start,f⟩
  · exact ⟨2,start,f⟩
  · exact ⟨3,start,f⟩

theorem size : chosen.card = 12 := by decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
