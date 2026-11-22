import MettapediaFourColor.OriginalTwoTipRecognition
import MettapediaFourColor.TwoTipRepeatedExtraContinuation

/-!
# Original-source induction consumes the whole repeated-extra continuation

The source-supplied recognized four-ear child is coloured whenever its
separated tips share their actual extra neighbour. Complete child fields
reconstruct the original source. The surviving recognized branch therefore
has adjacent tips or distinct extras, independently of a favourable
colouring choice. Both parent induction hypotheses, mixed one-to-three-ear
branches and original small bases remain explicit.
-/
namespace FourColor.OriginalTwoTipRepeatedExtraFrontier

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
              N.d.fst = NativeTightEarBatch.marker R core F ∧
              (N.k = 0 ∨ N.k = 4 ∨
                TwoTipRepeatedExtraCut.extra N ≠ TwoTipRepeatedExtraCut.otherExtra N)) ∧
          ∀ _colour : (rotationPrimalGraph F.map).Coloring (Fin 4), G.Colorable 4 := by
  rcases OriginalTwoTipRecognition.supplied source sphere degrees smaller sources with
      small | solved | pending
  · exact Or.inl small
  · exact Or.inr (Or.inl solved)
  · obtain ⟨entry,point,F,geometry,remote,odd,remaining,strict,branch,reconstruct⟩ := pending
    rcases branch with few | recognized
    · exact Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,
        Or.inl few,reconstruct⟩)
    · obtain ⟨N,atCore⟩ := recognized
      by_cases endpoint : N.k = 0 ∨ N.k = 4
      · exact Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,
          Or.inr ⟨N,atCore,endpoint.elim Or.inl (fun last => Or.inr (Or.inl last))⟩,
          reconstruct⟩)
      · by_cases shared : TwoTipRepeatedExtraCut.extra N = TwoTipRepeatedExtraCut.otherExtra N
        · have positive : 1 ≤ N.k := by omega
          have proper : N.k ≤ 3 := by have bound := N.bound; omega
          let R := rotation source entry
          let core := R.vertOf (R.alpha point)
          have faithful := SourceJointEarAbsorption.simple R (threes R core) F remaining.simple
          have count : Nat.card (rotationPrimalGraph F.map).Dart = Nat.card F.map.D :=
            (Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful)).symm
          have size : Nat.card (rotationPrimalGraph F.map).Dart ≤
              Nat.card source.toRotationSystem.D := by
            rw [count]
            exact strict.le
          have child := TwoTipRepeatedExtraContinuation.colourable N shared positive proper
            source.toRotationSystem size smaller sources
          exact Or.inr (Or.inl (reconstruct child.some))
        · exact Or.inr (Or.inr ⟨entry,point,F,geometry,remote,odd,remaining,strict,
            Or.inr ⟨N,atCore,Or.inr (Or.inr shared)⟩,reconstruct⟩)

end
end FourColor.OriginalTwoTipRepeatedExtraFrontier
