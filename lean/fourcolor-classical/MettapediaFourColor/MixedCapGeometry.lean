import MettapediaFourColor.MixedCapConsumers
import MettapediaFourColor.RowWheelGeometry

/-!
# The recognition obstruction lies in the actual short-cycle domain

The exchanged 88-vertex graph is a spherical triangulation of minimum
degree five. Its triangles are facial, every four-cycle has a chord,
and each induced five-cycle has an actual degree-five filling. Together
with the profile exclusions this refutes the specified combined supplier
inside its intended geometric domain. The extended repair colours it.
-/

namespace FourColor.MixedCapConsumers.Exchanged

open SimpleGraph Mettapedia.GraphTheory.FourColor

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
    (MixedCapFamily.rotation .exchanged .exchanged 1) :=
  RowWheelGeometry.geometric_domain rows (CappedAnnulus.outer _ _ _)
    (CappedAnnulus.triangular _ _ _) short_triangles short_fours short_fives (by
      intro v
      change 5 ≤ G.degree v
      rcases degree_domain v with h | h | h <;> omega)

theorem sphere : SphericalSixStarSupply.Sphere G
    (MixedCapFamily.rotation .exchanged .exchanged 1) := CappedAnnulus.sphere _ _ _

end FourColor.MixedCapConsumers.Exchanged
