import MettapediaFourColor.JointWheelCarrierPlanar
import MettapediaFourColor.JointWheelReconstruction
import MettapediaFourColor.QuotientDartColoring

/-!
# Simultaneous embedded reduction from a complete smaller colouring

The one planar carrier is labelled by the actual simultaneous vertex
quotient. Every supplied dart colour descends to one complete quotient
colouring, which reconstructs all wheels together. The dual is an
admissible smaller planar map and dart descent is strict for every
nonempty batch. Minimality is not needed by any result in this module.
-/

namespace FourColor.JointWheelCarrierRepair

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient JointWheelExterior
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Finite I]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : SimpleGraphDartRotation.Data G) (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (P : I → MatchedWheelOccurrence.Data G) (separated : Separated P)
  (apart : NoCross P) (boundaries : ∀ i, (G.induce (boundary P i)).Connected)

include sphere apart boundaries

/-- One complete colouring supplies all ports at once. Every unmodified
vertex and every retained dart observation refers to this same witness. -/
theorem reconstruct
    (k : {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} → Color)
    (proper : (QuotientDartGeometry.carrier rotation tri (quotient P separated)).GraphColoring k) :
    ∃ C : (source P separated).Coloring Color, ∃ full : G.Coloring Color,
      (∀ d, C (quotient P separated d.val.fst) = k d) ∧
      (∀ x, (∀ i j, x ≠ (P i).petal j) → full x = C (quotient P separated x)) ∧
      (∀ i, full (P i).hub = C (quotient P separated (P i).hub)) := by
  have faithful := (JointWheelCarrierPlanar.planar_and_faithful
    rotation tri sphere P separated apart boundaries).2
  let C := QuotientDartColoring.coloring rotation tri (quotient P separated)
    (JointWheelCarrierPlanar.label_surjective rotation sphere P separated)
    (fun a b same => (faithful a b).mpr same) k proper
  refine ⟨C, JointWheelReconstruction.reconstruct P separated C, ?_, ?_, ?_⟩
  · intro d
    exact QuotientDartColoring.coloring_dart _ _ _ _ _ _ _ d
  · exact JointWheelReconstruction.reconstruct_unchanged P separated C
  · exact JointWheelReconstruction.reconstruct_hub P separated C

/-- Full planar induction may consume the actual smaller dual. No
closure of a restricted degree class under contraction is asserted. -/
theorem smaller_admissible (i : I) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation tri (quotient P separated)).dual ∧
      Nat.card {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} <
        Nat.card G.Dart := by
  have planar := (JointWheelCarrierPlanar.planar_and_faithful
    rotation tri sphere P separated apart boundaries).1
  refine ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless _ _ _)⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain _ _ _)⟩,
        QuotientDartGeometry.dual_precubic _ _ _⟩,
      JointWheelQuotient.strict_darts P separated i⟩

end
end FourColor.JointWheelCarrierRepair
