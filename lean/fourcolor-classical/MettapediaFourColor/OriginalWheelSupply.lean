import MettapediaFourColor.NativeFourCycleChord
import MettapediaFourColor.JointWheelSupply
import MettapediaFourColor.JointWheelCarrierRepair

/-!
# Original-source wheel supply with only the induced-five filling condition

All triangle and four-cycle guards follow from the original five/six
sphere. The remaining condition is geometric: each induced five-cycle
bounds an actual degree-five star. Euler and packing then supply the
actual wheels, one smaller planar carrier and complete shared reconstruction.
The five-cycle filling condition is explicit and is not proved universal.
-/
namespace FourColor.OriginalWheelSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open MatchedWheelOccurrence JointWheelQuotient JointWheelExterior

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : SimpleGraphDartRotation.Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (filling : ∀ cycle : cycleGraph 5 ↪g G,
    ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i))

def geometry : WheelGeometricDomain.Data rotation where
  cyclic := sphere.cyclic
  triangular := fun d => EulerianDartGeometry.triangular rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere) d
  triangle_facial := fun _ _ _ => NativeFaceCorners.triangle_facial rotation sphere degrees
  four_cycle_chord := fun _ _ _ _ => NativeFourCycleChord.four_cycle_chord rotation sphere degrees
  five_filling := filling
  minimum_degree := by
    intro v
    rcases degrees v with five | six <;> omega

include sphere degrees filling in
theorem supplied :
    ∃ selected : Finset V, ∃ P : {x // x ∈ selected} → MatchedWheelOccurrence.Data G,
      (∀ i, (P i).hub = i.val) ∧ Separated P ∧ NoCross P ∧
      (∀ i, (G.induce (boundary P i)).Connected) ∧
      Fintype.card V - 72 ≤ 16807*selected.card :=
  JointWheelSupply.supplied rotation (geometry rotation sphere degrees filling) sphere degrees

include sphere degrees filling in
theorem strict_reduction (large : 72 < Fintype.card V) :
    ∃ selected : Finset V, ∃ P : {x // x ∈ selected} → MatchedWheelOccurrence.Data G,
      ∃ separated : Separated P, ∃ apart : NoCross P,
      ∃ boundaries : ∀ i, (G.induce (boundary P i)).Connected,
        0 < selected.card ∧
        Fintype.card V - 72 ≤ 16807*selected.card ∧
        Hypermap.PlanarBridgelessPlainPrecubic
          (QuotientDartGeometry.carrier rotation (geometry rotation sphere degrees filling).triangular
            (quotient P separated)).dual ∧
        Nat.card {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} <
          Nat.card G.Dart ∧
        ∀ k : {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} → Color,
          (QuotientDartGeometry.carrier rotation (geometry rotation sphere degrees filling).triangular
            (quotient P separated)).GraphColoring k →
          ∃ C : (source P separated).Coloring Color, ∃ full : G.Coloring Color,
            (∀ d, C (quotient P separated d.val.fst) = k d) ∧
            (∀ x, (∀ i j, x ≠ (P i).petal j) → full x = C (quotient P separated x)) ∧
            (∀ i, full (P i).hub = C (quotient P separated (P i).hub)) := by
  obtain ⟨selected,P,hubs,separated,apart,boundaries,budget⟩ :=
    supplied rotation sphere degrees filling
  have positive : 0 < selected.card := by omega
  obtain ⟨v,member⟩ := Finset.card_pos.mp positive
  let tri := (geometry rotation sphere degrees filling).triangular
  obtain ⟨admissible,strict⟩ := JointWheelCarrierRepair.smaller_admissible rotation tri sphere P
    separated apart boundaries ⟨v,member⟩
  refine ⟨selected,P,separated,apart,boundaries,positive,budget,admissible,strict,?_⟩
  intro k proper
  exact JointWheelCarrierRepair.reconstruct rotation tri sphere P separated apart boundaries k proper

end
end FourColor.OriginalWheelSupply
