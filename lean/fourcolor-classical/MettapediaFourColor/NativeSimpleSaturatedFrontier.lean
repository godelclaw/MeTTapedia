import MettapediaFourColor.NativeParallelCoreContinuation
import MettapediaFourColor.NativeSparseSaturatedFrontier

/-!
# The saturated unresolved frontier has no actual parallel edges

Joint cap accounting closes every core-parallel case under the explicit
strict induction hypothesis. Away simplicity then makes each unresolved
native map simple, including its marked core star. The remaining one to
five ears are still a geometric frontier, not solved finite base maps.
-/
namespace FourColor.NativeSimpleSaturatedFrontier
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual extends toSparse : NativeSparseSaturatedFrontier.Residual R core where
  simple : NativeSimpleCore.Simple R

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeParallelCoreContinuation.simple_or_colourable R geometry core upper remote odd
      away smaller with simple | solved
  · rcases NativeSparseSaturatedFrontier.supplied R core geometry minimum upper remote odd low
        away smaller sources with solved | remaining
    · exact Or.inl solved
    · exact Or.inr ⟨remaining, simple⟩
  · exact Or.inl solved

theorem remaining_cases (geometry : Geometry R)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12) (remaining : Residual R core) :
    1 ≤ (threes R core).card ∧ (threes R core).card ≤ 5 ∧
      (NativeCoreParity.oddOutside R core).card = 12 ∧
      degree R core = 2 * (threes R core).card + 6 :=
  NativeSparseSaturatedFrontier.remaining_cases R core geometry odd remaining.toSparse

theorem core_link_distinct (remaining : Residual R core) :
    Set.InjOn (fun d : R.D => R.vertOf (R.alpha d)) {d | R.vertOf d = core} := by
  intro a ha b hb same
  exact remaining.simple a b (ha.trans hb.symm) same

end
end FourColor.NativeSimpleSaturatedFrontier
