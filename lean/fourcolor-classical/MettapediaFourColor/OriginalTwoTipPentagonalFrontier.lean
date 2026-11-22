import MettapediaFourColor.OriginalTwoTipRepeatedExtraFrontier
import MettapediaFourColor.TwoTipSeparatedContinuation

/-!
# The original-source frontier consumes both separated-tip continuations

Actual smaller cap colourings are combined into a complete two-tip child
colouring, which reconstructs the original sphere. A rigid chord in the
distinct-extra outer disk supplies the requisite cut. Independent hats
supply the simultaneous cluster quotient. Together with the repeated-extra
case, this handles every separated tip. Both parent induction hypotheses,
adjacent tips, few ears and small bases remain.
-/
namespace FourColor.OriginalTwoTipPentagonalFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry EulerianSphere
open NativeThreeFringeSupply TwoTipRepeatedExtraCut TwoTipPentagonalContinuation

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
-- Actual compiled source, native and child maps have distinct nested vertex types.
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
              N.d.fst = NativeTightEarBatch.marker R core F ∧
              (N.k = 0 ∨ N.k = 4)) ∧
          ∀ _colour : (rotationPrimalGraph F.map).Coloring (Fin 4), G.Colorable 4 := by
  rcases OriginalTwoTipRepeatedExtraFrontier.supplied source sphere degrees smaller sources with
      small | solved | pending
  · exact Or.inl small
  · exact Or.inr (Or.inl solved)
  obtain ⟨entry,point,F,geometry,remote,odd,remaining,strict,branch,reconstruct⟩ := pending
  rcases branch with few | ⟨N,atCore,endpoint⟩
  · exact Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,
      Or.inl few,reconstruct⟩)
  let R := rotation source entry
  let core := R.vertOf (R.alpha point)
  have faithful := SourceJointEarAbsorption.simple R (threes R core) F remaining.simple
  have count : Nat.card (rotationPrimalGraph F.map).Dart = Nat.card F.map.D :=
    (Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful)).symm
  have size : Nat.card (rotationPrimalGraph F.map).Dart ≤
      Nat.card source.toRotationSystem.D := by rw [count]; exact strict.le
  by_cases cut : HasCut N
  · have child := TwoTipPentagonalContinuation.colourable N cut
      source.toRotationSystem size smaller
    exact Or.inr (Or.inl (reconstruct child.some))
  by_cases adjacent : N.k = 0 ∨ N.k = 4
  · exact Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,
      Or.inr ⟨N,atCore,adjacent⟩,reconstruct⟩)
  have distinct : extra N ≠ otherExtra N := endpoint.resolve_left
    (fun zero => adjacent (Or.inl zero)) |>.resolve_left (fun last => adjacent (Or.inr last))
  have child := TwoTipSeparatedContinuation.colourable N distinct (by omega)
    (by have := N.bound; omega) source.toRotationSystem size smaller
  exact Or.inr (Or.inl (reconstruct child.some))

end
end FourColor.OriginalTwoTipPentagonalFrontier
