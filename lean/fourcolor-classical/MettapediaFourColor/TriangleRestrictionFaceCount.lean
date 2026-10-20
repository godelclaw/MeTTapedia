import MettapediaFourColor.TriangleFaceRestriction
import Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedSpliceFaceCount

/-!
# Facial counts of the triangular retained-dart operation

The explicit three-step successor is the established first-return
permutation. Its facial orbits are therefore exactly the original facial
orbits meeting the retained darts. The complementary orbits disappear;
no surviving face is merged or counted twice.
-/

namespace FourColor.TriangleRestrictionFaceCount

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24SeamFaceArc GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24RetainedSpliceFaceCount

noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]
  (face : Perm D) (cube : ∀ d, face (face (face d)) = d) (keep : D → Prop)

theorem permutation_eq_first_return :
    TriangleFaceRestriction.permutation face cube keep = nextHitPerm face keep := by
  classical
  apply Equiv.ext
  intro d
  apply Subtype.ext
  let time := firstPositiveHitTime face keep d.val d.property
  have positive : 0 < time := firstPositiveHitTime_pos face keep d.val d.property
  have hits : keep ((face ^ time) d.val) :=
    firstPositiveHitTime_hits face keep d.val d.property
  have bound (k : ℕ) (pos : 0 < k) (hit : keep ((face ^ k) d.val)) : time ≤ k :=
    firstPositiveHitTime_le_of_hit face keep d.val d.property pos hit
  change (TriangleFaceRestriction.next face keep d).val = (face ^ time) d.val
  by_cases first : keep (face d.val)
  · have small : time ≤ 1 := bound 1 (by omega) (by simpa using first)
    have exact_time : time = 1 := by omega
    simp [TriangleFaceRestriction.next, first, exact_time]
  · by_cases second : keep (face (face d.val))
    · have small : time ≤ 2 := bound 2 (by omega)
        (by simpa only [pow_two, Perm.mul_apply] using second)
      have not_one : time ≠ 1 := by
        intro same
        exact first (by simpa only [same, pow_one] using hits)
      have exact_time : time = 2 := by omega
      simp [TriangleFaceRestriction.next, first, second, exact_time, pow_two]
    · have small : time ≤ 3 := bound 3 (by omega) (by
        simpa [pow_succ, cube] using d.property)
      have not_one : time ≠ 1 := by
        intro same
        exact first (by simpa only [same, pow_one] using hits)
      have not_two : time ≠ 2 := by
        intro same
        exact second (by simpa only [same, pow_two, Perm.mul_apply] using hits)
      have exact_time : time = 3 := by omega
      simp [TriangleFaceRestriction.next, first, second, exact_time,
        pow_succ, cube]

omit [Fintype D] [DecidableEq D] in
/-- Surviving facial cycles plus completely removed facial cycles equal
the original facial-cycle count. This uses the generic first-return orbit
equivalence rather than any finite triangle catalogue. -/
theorem cycle_count_balance [Finite D] :
    cycleCount (TriangleFaceRestriction.permutation face cube keep) +
      Nat.card (NonHitOrbit face keep) = cycleCount face := by
  classical
  let : Fintype D := Fintype.ofFinite _
  have splitting := card_permOrbit_eq_hit_add_nonHit face keep
  have hitting := Fintype.card_congr (hitOrbitEquivNextHitOrbit face keep)
  simp only [cycleCount, permutation_eq_first_return, Nat.card_eq_fintype_card]
  omega

end
end FourColor.TriangleRestrictionFaceCount
