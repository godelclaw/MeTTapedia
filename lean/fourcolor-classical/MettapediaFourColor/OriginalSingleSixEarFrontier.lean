import MettapediaFourColor.OriginalChordlessEarFrontier
import MettapediaFourColor.NativeSingleSixEarFrontier

/-!
# Original sources consume uniform single-six ear continuations

The actual odd and even fan operations are applied to source-derived
children, preserving whole-source ancestry, joint colourings and strict
dart descent. Every surviving even rim has two six-valent neighbours;
a surviving odd rim is all five-valent or has two. Both recursive
hypotheses and independent original small sources remain open obligations.
-/
namespace FourColor.OriginalSingleSixEarFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry EulerianSphere
open NativeThreeFringeSupply
open NativeTightEarInterface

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
-- The nested actual source, native ear and retained-child types need extra elaboration steps.
theorem supplied (sphere : SphericalSixStarSupply.Sphere G source)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller source.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller source.toRotationSystem) :
    Fintype.card V ≤ 72 ∨ G.Colorable 4 ∨
      ∃ entry : Entry source, ∃ point : entry.normal.Dart,
        let R := rotation source entry
        let core := R.vertOf (R.alpha point)
        ∃ F : NativeEarBatch.Form R (threes R core),
        ∃ child : Data (rotationPrimalGraph F.map),
        ∃ d : (rotationPrimalGraph F.map).Dart,
          Geometry R ∧
          (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) ∧
          (NativeCoreParity.oddOutside R core).card = 12 ∧
          NativeFanSaturatedFrontier.Residual R core ∧
          SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) child ∧
          d.fst = NativeTightEarBatch.marker R core F ∧
          (rotationPrimalGraph F.map).degree d.fst = (threes R core).card + 6 ∧
          Nat.card F.map.D < Nat.card G.Dart ∧
          (∀ i j : Fin ((threes R core).card + 6),
            (rotationPrimalGraph F.map).Adj (WheelNeighborhood.neighbor child d i)
              (WheelNeighborhood.neighbor child d j) → j = i - 1 ∨ j = i + 1) ∧
          (∀ e : {x : R.D // x ∈ marked R core},
            ∃ i j : Fin ((threes R core).card + 6),
              F.vertexMap (WheelNeighborhood.neighbor child d i) =
                NativeJointEarSupply.target R (connector R e.val false) ∧
              F.vertexMap (WheelNeighborhood.neighbor child d j) =
                NativeJointEarSupply.target R (connector R e.val true) ∧
              (j = i - 1 ∨ j = i + 1)) ∧
          (Even (threes R core).card → ∃ v w,
            (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v ∧
            (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
              v ≠ w ∧ degree F.map v = 6 ∧ degree F.map w = 6) ∧
          (∀ v, (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v →
            degree F.map v = 6 → ∃ w,
              (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
                v ≠ w ∧ degree F.map w = 6) ∧
          ∀ _colour : (rotationPrimalGraph F.map).Coloring (Fin 4), G.Colorable 4 := by
  rcases OriginalChordlessEarFrontier.supplied source sphere degrees smaller sources with
      small | solved | pending
  · exact Or.inl small
  · exact Or.inr (Or.inl solved)
  · obtain ⟨entry,point,F,child,d,geometry,remote,odd,remaining,spherical,atCore,arity,
        strict,pure,paired,reconstruct⟩ := pending
    let R := rotation source entry
    let core := R.vertOf (R.alpha point)
    have oldStrict : Nat.card R.D < Nat.card G.Dart :=
      OriginalWheelNativeSphere.strict_darts source (plain source entry)
    have native : NativeTwoSeamContinuation.Smaller R := by
      intro W F' vertices vertexEq edges edgeEq S marker geometry' minimum' upper' remote'
        odd' low' size
      exact smaller S marker geometry' minimum' upper' remote' odd' low' (size.trans oldStrict)
    rcases NativeSingleSixEarFrontier.supplied R core geometry remote remaining odd F native
        with solved | pendingProfile
    · obtain ⟨whole,_⟩ := OriginalWheelNativeDomain.reconstruct source sphere entry solved.some
      exact Or.inr (Or.inl ⟨whole⟩)
    · exact Or.inr (Or.inr ⟨entry,point,F,child,d,geometry,remote,odd,remaining,spherical,
        atCore,arity,strict,pure,paired,pendingProfile.1,pendingProfile.2,reconstruct⟩)

end
end FourColor.OriginalSingleSixEarFrontier
