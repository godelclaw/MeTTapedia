import MettapediaFourColor.FiniteWheelGeometry
import MettapediaFourColor.JointWheelPairedExample
import MettapediaFourColor.JointWheelEightExample

/-!
# Positive inhabitants of the complete wheel-recognition geometry

The actual neighbour lists and rotations of both colourable spherical
consumers satisfy every short-cycle field, not only the local occurrence
guards. The checks enumerate adjacent short walks and are interpreted by
the general soundness lemmas. No counterexample premise is involved.
-/

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  Mettapedia.GraphTheory.FourColor.GoertzelV24SeamFaceArcPartition.hitPointFintype

namespace FourColor.JointWheelPairedExample

theorem short_triangles : FiniteWheelGeometry.triangles star := by
  unfold FiniteWheelGeometry.triangles
  intro a
  fin_cases a <;> decide +kernel

theorem short_fours : FiniteWheelGeometry.fours star := by
  unfold FiniteWheelGeometry.fours
  intro a
  fin_cases a <;> decide +kernel

theorem short_fives : FiniteWheelGeometry.fives star := by
  unfold FiniteWheelGeometry.fives
  intro a
  fin_cases a <;> decide +kernel

theorem minimum_degree (v : V) : 5 ≤ graph.degree v := by
  rw [degree_length]
  fin_cases v <;> decide +kernel

theorem geometric_domain : WheelGeometricDomain.Data rotation := by
  exact {
    cyclic := cyclic
    triangular := triangular
    triangle_facial := fun _ _ _ =>
      FiniteWheelGeometry.triangle_facial star symmetric loopless steps outer short_triangles
    four_cycle_chord := fun _ _ _ _ =>
      FiniteWheelGeometry.four_cycle_chord star symmetric loopless short_fours
    five_filling := FiniteWheelGeometry.five_filling star symmetric loopless nodup short_fives
    minimum_degree := minimum_degree
  }

end FourColor.JointWheelPairedExample

namespace FourColor.JointWheelEightExample

theorem short_triangles : FiniteWheelGeometry.triangles star := by
  unfold FiniteWheelGeometry.triangles
  intro a
  fin_cases a <;> decide +kernel

theorem short_fours : FiniteWheelGeometry.fours star := by
  unfold FiniteWheelGeometry.fours
  intro a
  fin_cases a <;> decide +kernel

theorem short_fives : FiniteWheelGeometry.fives star := by
  unfold FiniteWheelGeometry.fives
  intro a
  fin_cases a <;> decide +kernel

theorem minimum_degree (v : V) : 5 ≤ graph.degree v := by
  rw [degree_length]
  fin_cases v <;> decide +kernel

theorem geometric_domain : WheelGeometricDomain.Data rotation := by
  exact {
    cyclic := cyclic
    triangular := triangular
    triangle_facial := fun _ _ _ =>
      FiniteWheelGeometry.triangle_facial star symmetric loopless steps outer short_triangles
    four_cycle_chord := fun _ _ _ _ =>
      FiniteWheelGeometry.four_cycle_chord star symmetric loopless short_fours
    five_filling := FiniteWheelGeometry.five_filling star symmetric loopless nodup short_fives
    minimum_degree := minimum_degree
  }

end FourColor.JointWheelEightExample
