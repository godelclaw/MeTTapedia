import MettapediaFourColor.NativeSimpleCore
import MettapediaFourColor.CoreRemoteQuotient

/-!
# A faithful quotient of a simple source has no off-core parallel edges

The only nonsingleton vertex fibre is the marked cluster. Two retained
native darts with identical noncore endpoints therefore have the same
two original endpoints and are the same original simple-graph dart.
-/
namespace FourColor.NativeQuotientSimpleCore

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeSimpleCore

variable {V E U W : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (G : SimpleGraph U) (q : U → W) (old : U)
  (label : V → W) (core : V)

theorem supplied (single : CoreRemoteQuotient.SingleCore q old)
    (labels : Function.Injective label) (atCore : label core = q old)
    (projection : R.D → G.Dart) (injective : Function.Injective projection)
    (source : ∀ d, label (R.vertOf d) = q (projection d).fst)
    (target : ∀ d, label (R.vertOf (R.alpha d)) = q (projection d).snd) : Away R core := by
  intro a b first second sameSource sameTarget
  have sourceAway : q (projection a).fst ≠ q old := by
    intro same
    exact first (labels ((source a).trans (same.trans atCore.symm)))
  have targetAway : q (projection a).snd ≠ q old := by
    intro same
    exact second (labels ((target a).trans (same.trans atCore.symm)))
  have sourceSame : (projection a).fst = (projection b).fst :=
    CoreRemoteQuotient.singleton q old single sourceAway
      ((source a).symm.trans ((congrArg label sameSource).trans (source b)))
  have targetSame : (projection a).snd = (projection b).snd :=
    CoreRemoteQuotient.singleton q old single targetAway
      ((target a).symm.trans ((congrArg label sameTarget).trans (target b)))
  apply injective
  apply SimpleGraph.Dart.ext
  exact Prod.ext sourceSame targetSame

end FourColor.NativeQuotientSimpleCore
