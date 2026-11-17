import MettapediaFourColor.NativeTightEightContinuation
import MettapediaFourColor.NativeSimpleContinuationFrontier

/-!
# Four-ear geometry strictly enlarges the supplied native continuation

A remaining tight fringe has five or six ears. The actual three- and
four-ear composites reconstruct complete colourings under the same
strict smaller-map induction hypothesis. Sparse fringes and propagation
of the stronger induction invariant remain explicit open obligations.
-/
namespace FourColor.NativeSimpleEightFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual extends toFourFrontier : NativeSimpleContinuationFrontier.Residual R core where
  tight_five : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6 →
    5 ≤ (threes R core).card

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeSimpleContinuationFrontier.supplied R core geometry minimum upper remote
      odd low away smaller
      with solved | remaining
  · exact Or.inl solved
  by_cases tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6
  · by_cases four : (threes R core).card = 4
    · exact Or.inl (NativeTightEightContinuation.supplied R core geometry remaining.degrees remote
        remaining.isolated remaining.noPair tight remaining.noShared away four smaller)
    · apply Or.inr
      refine ⟨remaining,fun _ => ?_⟩
      have bound := remaining.tight_four tight
      omega
  · exact Or.inr ⟨remaining,fun impossible => (tight impossible).elim⟩

end FourColor.NativeSimpleEightFrontier
