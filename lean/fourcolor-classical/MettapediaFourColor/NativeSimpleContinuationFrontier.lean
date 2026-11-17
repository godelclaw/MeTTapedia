import MettapediaFourColor.NativeTightSixContinuation
import MettapediaFourColor.NativeContinuationFrontier

/-!
# Source edge ancestry removes the tight three-ear continuation case

The actual joint ear/wheel operation closes that case under strict
smaller-map induction. With off-core simplicity supplied, a residual
tight region has four to six ears. The sparse branch and preservation
of the strengthened invariant through all recursive branches remain
separate obligations.
-/
namespace FourColor.NativeSimpleContinuationFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual extends NativeContinuationFrontier.Residual R core where
  tight_four : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6 →
    4 ≤ (threes R core).card

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeContinuationFrontier.supplied R core geometry minimum upper remote odd low smaller
      with solved | remaining
  · exact Or.inl solved
  by_cases tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6
  · by_cases three : (threes R core).card = 3
    · exact Or.inl (NativeTightSixContinuation.supplied R core geometry remaining.degrees remote
        remaining.isolated remaining.noPair tight remaining.noShared away three smaller)
    · apply Or.inr
      refine ⟨remaining,fun _ => ?_⟩
      rcases remaining.regime with tightCase | sparseCase
      · omega
      · omega
  · exact Or.inr ⟨remaining,fun impossible => (tight impossible).elim⟩

end FourColor.NativeSimpleContinuationFrontier
