import MettapediaFourColor.NativeThreeTwoFringeContinuation

/-!
# Two actual fringe contacts supply the three-star continuation

The source gives ordinary edges from the outer three-star to two distinct
hub neighbours. The native rotation locates their three-star indices; the
joint deletion-and-fold theorem supplies its own outside neighbour and
legal opposite pair. No successful fold is included among the hypotheses.
-/
namespace FourColor.NativeEightHubThreeContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (simple : NativeSimpleCore.Simple R)
  (geometry : Geometry R) (core x a b : V)
  (hub : degree R core = 8) (three : degree R x = 3)
  (fringe : ∀ v, (rotationPrimalGraph R).Adj core v → degree R v = 5)
  (ordinary : ∀ v, v ≠ core → v ≠ x → degree R v = 5 ∨ degree R v = 6)
  (first : (rotationPrimalGraph R).Adj core a)
  (second : (rotationPrimalGraph R).Adj core b)
  (xa : (rotationPrimalGraph R).Adj x a)
  (xb : (rotationPrimalGraph R).Adj x b) (different : a ≠ b)

include simple geometry hub three fringe ordinary first second xa xb different in
theorem colourable {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨d,source,target⟩ := xa
  have three' : degree R (R.vertOf d) = 3 := source ▸ three
  have atFirst : NativeThreeStar.neighbour R d 0 = a := target
  obtain ⟨e,eSource,eTarget⟩ := xb
  obtain ⟨j,same⟩ := NativeThreeStar.hub_dart R d geometry three' e
    (eSource.trans source.symm)
  have atSecond : NativeThreeStar.neighbour R d j = b :=
    (congrArg (fun q => R.vertOf (R.alpha q)) same).trans eTarget
  have notZero : j ≠ 0 := by
    intro zero
    rw [zero,atFirst] at atSecond
    exact different atSecond
  exact NativeThreeTwoFringeContinuation.colourable R simple geometry core hub fringe d three'
    (by simpa only [source] using ordinary) (by simpa only [atFirst] using first) j notZero
    (by simpa only [atSecond] using second) parent size smaller

end
end FourColor.NativeEightHubThreeContinuation
