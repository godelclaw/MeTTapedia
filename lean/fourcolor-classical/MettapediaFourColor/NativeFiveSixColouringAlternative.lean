import MettapediaFourColor.NativeFivePortSourceColouring
import MettapediaFourColor.NativeFiveSixOperationSupply

/-!
# An original five/six source is solved or supplies its actual wheel reduction

Unfilled source five-cycles are independently coloured by the native shore
construction. Otherwise the original wheel geometry applies. The alternative
therefore needs no diamond-profile repair base. The wheel's smaller output
still requires independent colouring; no closed induction is asserted here.
-/
namespace FourColor.NativeFiveSixColouringAlternative

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

include sphere degrees in
theorem colourable_or_filled : G.Colorable 4 ∨
    ∀ cycle : cycleGraph 5 ↪g G, ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i) := by
  by_cases filled : ∀ cycle : cycleGraph 5 ↪g G,
      ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i)
  · exact Or.inr filled
  · obtain ⟨cycle,unfilled⟩ := not_forall.mp filled
    exact Or.inl
      (NativeFivePortSourceColouring.colourable_of_unfilled rotation sphere degrees cycle unfilled)

include sphere degrees in
theorem alternative (large : 72 < Fintype.card V) : G.Colorable 4 ∨
    NativeFiveSixOperationSupply.WheelSupplied rotation sphere degrees := by
  rcases colourable_or_filled rotation sphere degrees with solved | filled
  · exact Or.inl solved
  · exact Or.inr (NativeFiveSixOperationSupply.wheels rotation sphere degrees large filled)

end
end FourColor.NativeFiveSixColouringAlternative
