import MettapediaFourColor.NativeFourEarContinuation
import MettapediaFourColor.NativeSmallEarChordlessFrontier
import MettapediaFourColor.NativeOffCoreParallelExclusion

/-!
# Native strict descent reduces to the mixed chordless rims with few ears

Away simplicity follows from the native induction domain itself. After
consuming the existing reductions, each unresolved map has one, two or
three isolated ears. The same actual joint deletion supplies a chordless
rim with its paired pentagons and at least two six-valent neighbours.
-/
namespace FourColor.NativeFewEarFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual : Prop where
  front : NativeFanSaturatedFrontier.Residual R core
  few : (threes R core).card ≤ 3
  saturated : (NativeCoreParity.oddOutside R core).card = 12
  child : ∃ F : NativeEarBatch.Form R (threes R core),
    NativeSmallEarChordlessFrontier.Ordered R core F ∧
      ∃ v w,
        (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v ∧
        (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
        v ≠ w ∧ degree F.map v = 6 ∧ degree F.map w = 6

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (smaller : NativeTwoSeamContinuation.Smaller R)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  have faithful := NativeOffCoreParallelExclusion.away R geometry core minimum upper remote
  rcases NativeFourEarContinuation.supplied R core geometry minimum upper remote odd low
      faithful smaller sources with solved | ⟨remaining,few⟩
  · exact Or.inl solved
  have full := (NativeFanSaturatedFrontier.remaining_cases R core geometry odd remaining).2.2.1
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry remaining.isolated
  rcases NativeSmallEarChordlessFrontier.supplied R core geometry remote remaining full F smaller
    with solved | ordered
  · exact Or.inl solved
  rcases NativeMixedEarFrontier.supplied R core geometry remote remaining full F smaller
    with solved | mixed
  · exact Or.inl solved
  · exact Or.inr ⟨remaining,few,full,F,ordered,mixed⟩

end
end FourColor.NativeFewEarFrontier
