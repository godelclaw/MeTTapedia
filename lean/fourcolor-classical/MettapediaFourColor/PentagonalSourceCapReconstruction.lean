import MettapediaFourColor.PentagonalSourceConeNormalization
import MettapediaFourColor.FiveCycleCapAdmission

/-!
# The two actual pentagonal shores jointly reconstruct the saved two-tip sphere

One shore's degrees are read from its actual retained darts. Degree
addition across the cut supplies the entire opposite degree profile.
The common-ear operation handles both fans with two high vertices.
All twelve complete child colourings are obtained from the explicit
parent induction hypothesis and used by the joint reconstruction.
-/
namespace FourColor.PentagonalSourceCapReconstruction

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open PentagonalSourceAdmissionControl

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private theorem left_counts (i : Fin 5) :
    (keptDarts (cycle i)).card + 1 = FiveCycleCapAdmission.alternating false i := by
  fin_cases i <;> decide +kernel

private theorem total_counts (i : Fin 5) :
    FiveCycleCapAdmission.alternating false i + FiveCycleCapAdmission.alternating true i =
      (TwoTipDistinctControl.star (cycle i)).length + 4 := by
  fin_cases i <;> decide +kernel

attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype

local instance (priority := 2000) sourceAdj : DecidableRel graph.Adj :=
  fun a b => Classical.propDecidable (graph.Adj a b)

abbrev reverse := FiveCycleNativeDegreeSum.reverseCut source cycle side cut

theorem left (i : Fin 5) :
    FiveCycleCapAdmission.degrees source cycle side cut i =
      FiveCycleCapAdmission.alternating false i :=
  (PentagonalSourceConeNormalization.port_degree i).trans (left_counts i)

theorem right (i : Fin 5) :
    FiveCycleCapAdmission.degrees source cycle (fun f => ¬ side f) reverse i =
      FiveCycleCapAdmission.alternating true i := by
  have sum := FiveCycleConeDegree.complementary_sum source sourceSphere cycle side cut i
  change FiveCycleCapAdmission.degrees source cycle side cut i +
      FiveCycleCapAdmission.degrees source cycle (fun f => ¬ side f) reverse i =
    graph.degree (cycle i) + 4 at sum
  rw [left,source_degree,← total_counts] at sum
  exact Nat.add_left_cancel sum

theorem colourable (smaller : NativeTwoSeamContinuation.Smaller system) :
    graph.Colorable 4 := by
  have outside : Nonempty {f // ¬¬ side f} := by simpa only [not_not] using selected
  have strictRight := FiveCycleNativeCone.strict_darts source sourceSphere cycle
    (fun f => ¬ side f) reverse source_minimum unfilled other outside
  have leftGuards : FiveCycleCapAdmission.Guards
      (FiveCycleCapAdmission.degrees source cycle side cut) :=
    (funext left).symm ▸ FiveCycleCapAdmission.alternating_guards false
  have rightGuards : FiveCycleCapAdmission.Guards
      (FiveCycleCapAdmission.degrees source cycle (fun f => ¬ side f) reverse) :=
    (funext right).symm ▸ FiveCycleCapAdmission.alternating_guards true
  exact FiveCycleCapAdmission.colourable source sourceSphere cycle system smaller
    source_minimum source_upper side cut reverse strict_darts strictRight leftGuards rightGuards

end
end FourColor.PentagonalSourceCapReconstruction
