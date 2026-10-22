import MettapediaFourColor.TwoChordJointMilestone
import MettapediaFourColor.RowWheelGeometry

/-!
# The boundary-lock consumer satisfies the short-cycle geometric guards

The 88-vertex sphere with two boundary-locked caps has only degrees five, six and seven. Its actual
rotation has facial triangles, chorded four-cycles and degree-five fillings
of induced five-cycles. The locked smaller witness and the constructed
compatible field are therefore controls in this same geometric domain.
-/

namespace FourColor.TwoChordJointFamily.Locked88

open SimpleGraph Mettapedia.GraphTheory.FourColor

abbrev V := Vertex 1
abbrev G := graph 1
abbrev rows := CappedAnnulus.rows A A 1

set_option maxRecDepth 65536

theorem short_triangles : RowWheelGeometry.triangles rows := by
  unfold RowWheelGeometry.triangles
  intro a
  rcases a with (a | a) | ⟨i,c⟩
  · fin_cases a <;> decide +kernel
  · fin_cases a <;> decide +kernel
  · fin_cases i <;> fin_cases c <;> decide +kernel

theorem short_fours : RowWheelGeometry.fours rows := by
  unfold RowWheelGeometry.fours
  intro a
  rcases a with (a | a) | ⟨i,c⟩
  · fin_cases a <;> decide +kernel
  · fin_cases a <;> decide +kernel
  · fin_cases i <;> fin_cases c <;> decide +kernel

set_option maxHeartbeats 600000 in
-- Follow adjacent five-step walks in this one actual geometric witness.
theorem short_fives : RowWheelGeometry.fives rows := by
  unfold RowWheelGeometry.fives
  intro a
  rcases a with (a | a) | ⟨i,c⟩
  · fin_cases a <;> decide +kernel
  · fin_cases a <;> decide +kernel
  · fin_cases i <;> fin_cases c <;> decide +kernel

theorem geometric_domain : WheelGeometricDomain.Data
    (CappedAnnulus.rotation A A 1) :=
  RowWheelGeometry.geometric_domain rows (CappedAnnulus.outer _ _ _)
    (CappedAnnulus.triangular _ _ _) short_triangles short_fours short_fives (by
      intro v
      change 5 ≤ G.degree v
      have degrees := TwoChordJointFamily.degree_domain 1 v
      change G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7 at degrees
      omega)

theorem sphere : SphericalSixStarSupply.Sphere G
    (CappedAnnulus.rotation A A 1) := CappedAnnulus.sphere _ _ _

end FourColor.TwoChordJointFamily.Locked88
