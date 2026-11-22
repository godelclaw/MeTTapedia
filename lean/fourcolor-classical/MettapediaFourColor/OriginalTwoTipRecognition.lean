import MettapediaFourColor.OriginalTwoTipEarFrontier
import MettapediaFourColor.TwoTipFourRecognition

/-!
# Original five/six sources consume complete two-tip recognition

The four-ear branch now supplies an actual whole-graph joint-model
recognition, centred at the inherited source core. Complete child
colourings reconstruct the entire original source. Smaller-source and
native induction hypotheses, one-to-three-ear branches, and the original
small sources remain explicit.
-/
namespace FourColor.OriginalTwoTipRecognition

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
-- Actual original, native and joint-model vertex types are retained in this consumer.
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
          ((threes R core).card ≤ 3 ∨
            ∃ N : TwoTipFourRecognition.Form (rotationPrimalGraph F.map),
              N.d.fst = NativeTightEarBatch.marker R core F) ∧
          ∀ _colour : (rotationPrimalGraph F.map).Coloring (Fin 4), G.Colorable 4 := by
  rcases OriginalTwoTipEarFrontier.supplied source sphere degrees smaller sources with
      small | solved | pending
  · exact Or.inl small
  · exact Or.inr (Or.inl solved)
  · obtain ⟨entry,point,F,geometry,remote,odd,remaining,strict,branch,reconstruct⟩ := pending
    refine Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,?_,reconstruct⟩)
    rcases branch with few | ordered
    · exact Or.inl few
    · exact Or.inr (TwoTipFourRecognition.of_ordered _ _ F ordered)

end
end FourColor.OriginalTwoTipRecognition
