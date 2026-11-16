import MettapediaFourColor.NativePentacapReduction
import MettapediaFourColor.OriginalWheelSupply

/-!
# Every original five/six sphere above seventy-two supplies a strict operation

If every induced five-cycle has a degree-five filling, source geometry
supplies a nonempty separated matched-wheel batch. Otherwise native
peeling supplies the existing shared diamond operation. Both conclusions
retain actual smaller planar carriers, complete reconstruction and strict
original-dart descent. Their outputs need not remain five/six spheres.
The at-most-seventy-two residual is not solved by this theorem.
-/
namespace FourColor.NativeFiveSixOperationSupply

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

/-- A geometrically supplied wheel batch with its actual carrier and complete
colouring consumer. All fields are conclusions of source geometry. -/
def WheelSupplied : Prop :=
  ∃ filling : ∀ cycle : cycleGraph 5 ↪g G,
      ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i),
    ∃ selected : Finset V, ∃ P : {x // x ∈ selected} → MatchedWheelOccurrence.Data G,
      ∃ separated : Separated P, ∃ _apart : NoCross P,
      ∃ _boundaries : ∀ i, (G.induce (boundary P i)).Connected,
        0 < selected.card ∧
        Fintype.card V - 72 ≤ 16807*selected.card ∧
        Hypermap.PlanarBridgelessPlainPrecubic
          (QuotientDartGeometry.carrier rotation
            (OriginalWheelSupply.geometry rotation sphere degrees filling).triangular
            (quotient P separated)).dual ∧
        Nat.card {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} <
          Nat.card G.Dart ∧
        ∀ k : {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} → Color,
          (QuotientDartGeometry.carrier rotation
            (OriginalWheelSupply.geometry rotation sphere degrees filling).triangular
            (quotient P separated)).GraphColoring k → G.Colorable 4

include sphere degrees in
theorem wheels (large : 72 < Fintype.card V)
    (filling : ∀ cycle : cycleGraph 5 ↪g G,
      ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i)) :
    WheelSupplied rotation sphere degrees := by
  obtain ⟨selected,P,separated,apart,boundaries,positive,budget,planar,strict,reconstruct⟩ :=
    OriginalWheelSupply.strict_reduction rotation sphere degrees filling large
  refine ⟨filling,selected,P,separated,apart,boundaries,positive,budget,planar,strict,?_⟩
  intro k proper
  obtain ⟨_,full,_,_,_⟩ := reconstruct k proper
  have colours : Fintype.card Color = 4 := by decide +kernel
  have result := full.colorable
  rwa [colours] at result

include sphere degrees in
theorem alternative (large : 72 < Fintype.card V) :
    WheelSupplied rotation sphere degrees ∨
      NativePentacapReduction.Diamond.Supplied rotation sphere degrees := by
  by_cases filling : ∀ cycle : cycleGraph 5 ↪g G,
      ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i)
  · exact Or.inl (wheels rotation sphere degrees large filling)
  · obtain ⟨cycle,unfilled⟩ := not_forall.mp filling
    exact Or.inr (NativePentacapReduction.Diamond.from_unfilled
      rotation sphere degrees cycle unfilled)

end
end FourColor.NativeFiveSixOperationSupply
