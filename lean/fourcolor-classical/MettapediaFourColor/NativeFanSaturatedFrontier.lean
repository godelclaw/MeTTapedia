import MettapediaFourColor.NativeFiveEarFanContinuation

/-!
# Supplied fan repair closes the five-ear saturated branch

The actual joint ear deletion and its geometrically selected fan repair
reconstruct every five-ear parent under strict native induction. The
unresolved simple saturated frontier consequently has at most four ears.
This does not discharge either complete induction hypothesis.
-/
namespace FourColor.NativeFanSaturatedFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual extends toSimple : NativeSimpleSaturatedFrontier.Residual R core where
  at_most_four : (threes R core).card ≤ 4

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeSimpleSaturatedFrontier.supplied R core geometry minimum upper remote odd low away
      smaller sources with solved | remaining
  · exact Or.inl solved
  have count := NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining
  by_cases five : (threes R core).card = 5
  · obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry remaining.isolated
    exact Or.inl (NativeFiveEarFanContinuation.colourable R core geometry remote remaining
      count.2.2.1 five F smaller)
  · exact Or.inr ⟨remaining,by omega⟩

theorem remaining_cases (geometry : Geometry R)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12) (remaining : Residual R core) :
    1 ≤ (threes R core).card ∧ (threes R core).card ≤ 4 ∧
      (NativeCoreParity.oddOutside R core).card = 12 ∧
      degree R core = 2 * (threes R core).card + 6 := by
  have count := NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining.toSimple
  exact ⟨count.1,remaining.at_most_four,count.2.2⟩

end
end FourColor.NativeFanSaturatedFrontier
