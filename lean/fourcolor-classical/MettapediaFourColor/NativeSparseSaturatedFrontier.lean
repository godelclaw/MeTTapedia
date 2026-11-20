import MettapediaFourColor.NativeSourceReturnFrontier
import MettapediaFourColor.NativeTightTwelveContinuation

/-!
# Tight annulus continuation leaves only sparse saturated fringes

The actual six-ear matched-wheel continuation consumes the last tight
packing case. All unresolved native inputs have one to five isolated ears,
twelve odd noncore vertices and core degree twice the ear count plus six.
These are necessary geometric conditions, not a finite graph classification.
Both strict recursive interfaces remain explicit.
-/
namespace FourColor.NativeSparseSaturatedFrontier
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual extends toSourceFrontier : NativeSourceReturnFrontier.Residual R core where
  atMostFive : (threes R core).card ≤ 5

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeSourceReturnFrontier.supplied R core geometry minimum upper remote odd low away
      smaller sources with solved | remaining
  · exact Or.inl solved
  obtain ⟨_,bound,full,_⟩ :=
    NativeSourceReturnFrontier.remaining_cases R core geometry odd remaining
  by_cases six : (threes R core).card = 6
  · have tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6 := by omega
    exact Or.inl (NativeTightTwelveContinuation.supplied R core geometry remaining.degrees
      remote remaining.isolated remaining.noPair tight remaining.noShared away six smaller)
  · exact Or.inr ⟨remaining,by omega⟩

theorem remaining_cases (geometry : Geometry R)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (remaining : Residual R core) :
    1 ≤ (threes R core).card ∧ (threes R core).card ≤ 5 ∧
      (NativeCoreParity.oddOutside R core).card = 12 ∧
      degree R core = 2 * (threes R core).card + 6 := by
  obtain ⟨positive,_,full,balance⟩ := NativeSourceReturnFrontier.remaining_cases R core geometry
    odd remaining.toSourceFrontier
  exact ⟨positive,remaining.atMostFive,full,balance⟩

theorem not_tight (geometry : Geometry R)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (remaining : Residual R core) :
    (NativeCoreParity.oddOutside R core).card ≠ (threes R core).card + 6 := by
  obtain ⟨_,small,full,_⟩ := remaining_cases R core geometry odd remaining
  omega

end
end FourColor.NativeSparseSaturatedFrontier
