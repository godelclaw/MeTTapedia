import MettapediaFourColor.NativeJointEarReduction
import MettapediaFourColor.NativePaidThreeSupply

/-!
# The twelve-odd budget supplies a high-core continuation

With no four-valent fringe, either an actual three-star has an odd
noncore neighbour, or every such star has six-valent noncore neighbours.
In the latter case Euler curvature and cyclic packing supply two ears
at one core-edge occurrence whenever the core degree is at least nineteen.
Failure of these alternatives bounds only the core degree, not map size.
-/
namespace FourColor.NativeTwelveOddSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V) (geometry : Geometry R)

def PaidEar : Prop :=
  ∃ d : R.D, degree R (R.vertOf d) = 3 ∧ neighbour R d 0 = core ∧
    ∃ i : Fin 3, i ≠ 0 ∧ Odd (degree R (neighbour R d i))

theorem degrees (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (noFour : ∀ v, v ≠ core → degree R v ≠ 4) :
    ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6 := by
  intro v away
  have low := minimum v
  have high := upper v away
  have different := noFour v away
  omega

include geometry

theorem paid_or_isolated
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) :
    PaidEar R core ∨
      ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
        (rotationPrimalGraph R).Adj v w → degree R w = 6 := by
  by_cases paid : PaidEar R core
  · exact Or.inl paid
  · apply Or.inr
    intro v away three w different edge
    by_contra notSix
    have odd : Odd (degree R w) := by
      rcases degrees w different with h | h | h
      · rw [h]; decide
      · rw [h]; decide
      · exact False.elim (notSix h)
    have near : (rotationPrimalGraph R).Adj core v := by
      by_contra absent
      have low := remote v away absent
      omega
    obtain ⟨e,source,target⟩ := near
    let d := R.alpha e
    have hub : R.vertOf d = v := target
    have atCore : neighbour R d 0 = core := by
      change R.vertOf (R.alpha (R.alpha e)) = core
      simpa only [R.alpha_involutive] using source
    have nativeThree : degree R (R.vertOf d) = 3 := by rw [hub]; exact three
    obtain ⟨x,src,dst⟩ := edge
    obtain ⟨i,same⟩ := hub_dart R d geometry nativeThree x (src.trans hub.symm)
    have value : neighbour R d i = w :=
      (congrArg (fun y => R.vertOf (R.alpha y)) same).trans dst
    have notZero : i ≠ 0 := by
      intro zero
      rw [zero,atCore] at value
      exact different value.symm
    exact paid ⟨d,nativeThree,atCore,i,notZero,by rwa [value]⟩

theorem high_core_pressure
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (high : 19 ≤ degree R core) :
    (NativeCoreParity.oddOutside R core).card <
      (NativeThreeFringeSupply.threes R core).card + 6 := by
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  omega

theorem pressure_failure_bound
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (absent : ¬ (NativeCoreParity.oddOutside R core).card <
      (NativeThreeFringeSupply.threes R core).card + 6) :
    degree R core ≤ 18 := by
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  omega

theorem alternative
    (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (noFour : ∀ v, v ≠ core → degree R v ≠ 4)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12) :
    degree R core ≤ 18 ∨ PaidEar R core ∨
      ∃ d : R.D, R.vertOf d = core ∧
        degree R (NativeJointEarSupply.target R d) = 3 ∧
        degree R (NativeJointEarSupply.target R (R.rho (R.rho d))) = 3 ∧
        NativeJointEarSupply.target R d ≠
          NativeJointEarSupply.target R (R.rho (R.rho d)) ∧
        degree R (NativeJointEarSupply.target R (R.rho d)) = 6 := by
  by_cases small : degree R core ≤ 18
  · exact Or.inl small
  · apply Or.inr
    have profile := degrees R core minimum upper noFour
    rcases paid_or_isolated R core geometry profile remote with paid | isolated
    · exact Or.inl paid
    · apply Or.inr
      exact NativeJointEarSupply.supplied_pair R core geometry minimum profile remote isolated
        (high_core_pressure R core geometry profile odd (by omega))

end
end FourColor.NativeTwelveOddSupply
