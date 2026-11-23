import MettapediaFourColor.TwoTipSeparatedContinuation

/-!
# All four-ear saturated native maps have a strict continuation

The actual ear deletion supplies either a colouring or the ordered
two-tip sphere. The conclusion covers both adjacent and separated tips.
Its child colourings use the explicit native and original-source induction
hypotheses, and the complete child field reconstructs through the ear batch.
-/
namespace FourColor.NativeFourEarContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

theorem colourable (geometry : Geometry R)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (remaining : NativeFanSaturatedFrontier.Residual R core)
    (odd : (NativeCoreParity.oddOutside R core).card = 12)
    (four : (threes R core).card = 4)
    (smaller : NativeTwoSeamContinuation.Smaller R)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry remaining.isolated
  rcases NativeFourEarTwoTipFrontier.supplied R core geometry remote remaining odd F four
      smaller with solved | ordered
  · exact solved
  obtain ⟨N,_⟩ := TwoTipFourRecognition.of_ordered R core F ordered
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,strict⟩ := ordered
  have child := TwoTipSeparatedContinuation.colourable_all N R strict.le smaller sources
  obtain ⟨full,_⟩ := F.reconstruct child.some
  exact ⟨full⟩

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨
      (NativeFanSaturatedFrontier.Residual R core ∧ (threes R core).card ≤ 3) := by
  rcases NativeFanSaturatedFrontier.supplied R core geometry minimum upper remote odd low
      away smaller sources with solved | remaining
  · exact Or.inl solved
  have count := NativeFanSaturatedFrontier.remaining_cases R core geometry odd remaining
  by_cases four : (threes R core).card = 4
  · exact Or.inl (colourable R core geometry remote remaining count.2.2.1 four smaller sources)
  · exact Or.inr ⟨remaining,by omega⟩

end
end FourColor.NativeFourEarContinuation
