import MettapediaFourColor.NativeReserveEarContinuation
import MettapediaFourColor.NativeSimpleEightFrontier

/-!
# Only a saturated six-ear tight fringe remains

A second actual ear supplies low-fringe survival. Any spare odd slot then
funds deletion and strict native continuation. This removes the five-ear
tight case and every nonsaturated multiple-ear sparse case. A remaining
sparse fringe either has one ear or uses all twelve odd slots.
-/
namespace FourColor.NativeReserveEarFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual extends toEightFrontier : NativeSimpleEightFrontier.Residual R core where
  saturated : 2 ≤ (threes R core).card → (NativeCoreParity.oddOutside R core).card = 12
  tight_six : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6 →
    (threes R core).card = 6

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeSimpleEightFrontier.supplied R core geometry minimum upper remote odd low away
      smaller with solved | remaining
  · exact Or.inl solved
  by_cases two : 2 ≤ (threes R core).card
  · by_cases saturated : (NativeCoreParity.oddOutside R core).card = 12
    · refine Or.inr ⟨remaining,fun _ => saturated,?_⟩
      intro tight
      omega
    · exact Or.inl (NativeReserveEarContinuation.supplied R core geometry upper remote
        (by omega) two smaller)
  · refine Or.inr ⟨remaining,fun impossible => (two impossible).elim,?_⟩
    intro tight
    have five := remaining.tight_five tight
    omega

end FourColor.NativeReserveEarFrontier
