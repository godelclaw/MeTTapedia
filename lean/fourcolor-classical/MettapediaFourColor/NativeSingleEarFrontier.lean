import MettapediaFourColor.NativeSingleEarRebase

/-!
# A supplied marker change removes the low-core single-ear cases

A remaining single ear has a core of degree at least six. The other sparse
states saturate the twelve-odd budget, and a tight residual has exactly six
ears. These degree conditions classify the current unresolved frontier;
they are not solved terminal classes or a completed source theorem.
-/
namespace FourColor.NativeSingleEarFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual extends toReserveFrontier : NativeReserveEarFrontier.Residual R core where
  single_core_degree : (threes R core).card = 1 → 6 ≤ degree R core

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeReserveEarFrontier.supplied R core geometry minimum upper remote odd low away
      smaller with solved | remaining
  · exact Or.inl solved
  by_cases candidate : (threes R core).card = 1 ∧ degree R core ≤ 5
  · obtain ⟨one,small⟩ := candidate
    have balance := NativeThreeFringeSupply.curvature_balance R core geometry remaining.degrees
    have atLeastFour : 4 ≤ degree R core := by
      rcases remaining.regime with tight | sparse
      · have six := remaining.tight_six tight.2.2.1
        omega
      · omega
    have coreDegree : degree R core = 4 ∨ degree R core = 5 := by omega
    exact Or.inl (NativeSingleEarRebase.supplied R core geometry remaining.degrees remote
      remaining.isolated one coreDegree smaller)
  · refine Or.inr ⟨remaining,?_⟩
    intro one
    by_contra small
    exact candidate ⟨one,by omega⟩

theorem remaining_cases (geometry : Geometry R)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (remaining : Residual R core) :
    ((threes R core).card = 6 ∧ (NativeCoreParity.oddOutside R core).card = 12 ∧
      degree R core = 18) ∨
    ((threes R core).card = 1 ∧ 6 ≤ degree R core ∧ degree R core ≤ 8 ∧
      (NativeCoreParity.oddOutside R core).card = degree R core + 4) ∨
    (2 ≤ (threes R core).card ∧ (threes R core).card ≤ 5 ∧
      (NativeCoreParity.oddOutside R core).card = 12 ∧
      degree R core = 2 * (threes R core).card + 6) := by
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry remaining.degrees
  rcases remaining.regime with tight | sparse
  · have six := remaining.tight_six tight.2.2.1
    have full := remaining.saturated (by omega)
    exact Or.inl ⟨six,full,by omega⟩
  · right
    by_cases single : (threes R core).card = 1
    · exact Or.inl ⟨single,remaining.single_core_degree single,by omega,by omega⟩
    · have two : 2 ≤ (threes R core).card := by omega
      have full := remaining.saturated two
      exact Or.inr ⟨two,sparse.2.1,full,by omega⟩

end FourColor.NativeSingleEarFrontier
