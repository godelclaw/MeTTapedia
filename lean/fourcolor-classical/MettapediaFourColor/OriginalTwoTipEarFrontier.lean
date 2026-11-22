import MettapediaFourColor.OriginalMixedEarFrontier
import MettapediaFourColor.NativeFourEarTwoTipFrontier

/-!
# Actual original sources consume the canonical four-ear link supply

An original five/six sphere either is small, is coloured, or supplies an
actual strict ear child. Its remaining four-ear case has two six-valent
tips separated by two even paths in the child's own rotation. Complete
child colourings still reconstruct the entire original source. One-to-three
ear cases remain explicit, as do both strict colouring induction hypotheses
and the original small bases.
-/
namespace FourColor.OriginalTwoTipEarFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry EulerianSphere
open NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)

local instance (entry : Entry source) : Finite entry.normal.Dart := entry.normal.finite
local instance (entry : Entry source) : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance (entry : Entry source) : Finite (plain source entry).normal.Dart :=
  entry.normal.finite
local instance (entry : Entry source) : Fintype (plain source entry).normal.Dart :=
  Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq (plain source entry).normal.Dart :=
  entry.normal.decEq

set_option maxHeartbeats 1000000 in
-- Nested actual source, ear-child and ordered-star types require extra elaboration steps.
theorem supplied (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller source.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller source.toRotationSystem) :
    Fintype.card V ≤ 72 ∨ G.Colorable 4 ∨
      ∃ entry : Entry source, ∃ point : entry.normal.Dart,
        let R := rotation source entry
        let core := R.vertOf (R.alpha point)
        ∃ F : NativeEarBatch.Form R (threes R core),
          Geometry R ∧
          (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) ∧
          (NativeCoreParity.oddOutside R core).card = 12 ∧
          NativeFanSaturatedFrontier.Residual R core ∧
          Nat.card F.map.D < Nat.card G.Dart ∧
          ((threes R core).card ≤ 3 ∨ NativeFourEarTwoTipFrontier.Ordered R core F) ∧
          ∀ _colour : (rotationPrimalGraph F.map).Coloring (Fin 4), G.Colorable 4 := by
  rcases OriginalMixedEarFrontier.supplied source sphere degrees smaller sources with
      small | solved | pending
  · exact Or.inl small
  · exact Or.inr (Or.inl solved)
  · obtain ⟨entry,point,F,_child,_d,geometry,remote,odd,remaining,_spherical,_atCore,_arity,
        strict,_pure,_paired,_mixed,reconstruct⟩ := pending
    let R := rotation source entry
    let core := R.vertOf (R.alpha point)
    by_cases four : (threes R core).card = 4
    · have oldStrict : Nat.card R.D < Nat.card G.Dart :=
        OriginalWheelNativeSphere.strict_darts source (plain source entry)
      have native : NativeTwoSeamContinuation.Smaller R := by
        intro W F' vertices vertexEq edges edgeEq S marker geometry' minimum' upper' remote'
          odd' low' size
        exact smaller S marker geometry' minimum' upper' remote' odd' low' (size.trans oldStrict)
      rcases NativeFourEarTwoTipFrontier.supplied R core geometry remote remaining odd F four
          native with solved | ordered
      · obtain ⟨whole,_⟩ := OriginalWheelNativeDomain.reconstruct source sphere entry solved.some
        exact Or.inr (Or.inl ⟨whole⟩)
      · exact Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,
          Or.inr ordered,reconstruct⟩)
    · have small : (threes R core).card ≤ 3 := by
        have upper : (threes R core).card ≤ 4 := remaining.at_most_four
        omega
      exact Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,
        Or.inl small,reconstruct⟩)

end
end FourColor.OriginalTwoTipEarFrontier
