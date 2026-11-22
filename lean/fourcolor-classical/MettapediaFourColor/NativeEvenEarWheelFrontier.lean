import MettapediaFourColor.NativeEvenEarWheelContinuation
import MettapediaFourColor.NativeFanSaturatedFrontier

/-!
# Even saturated ear frontiers with all-five rims close

The actual whole-wheel continuation consumes every all-five child rim
at an even ear count. In the remaining even branch a genuine six-valent
core neighbour must exist. This is a geometric branch distinction; no
colouring-choice predicate replaces the native induction hypothesis.
-/
namespace FourColor.NativeEvenEarWheelFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeFanSaturatedFrontier.Residual R core)
  (odd : (NativeCoreParity.oddOutside R core).card = 12)
  (F : NativeEarBatch.Form R (threes R core))
  (smaller : NativeTwoSeamContinuation.Smaller R)

include geometry remote remaining odd smaller in
theorem supplied : (rotationPrimalGraph R).Colorable 4 ∨
    (Even (threes R core).card → ∃ v,
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v ∧
        degree F.map v = 6) := by
  by_cases even : Even (threes R core).card
  · by_cases allFive : ∀ v,
        (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v →
          degree F.map v = 5
    · have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry odd.le remaining
      exact Or.inl (NativeEvenEarWheelContinuation.colourable R core geometry remaining.degrees
        remote remaining.isolated remaining.noShared F remaining.simple cases.2.2.2 even
        (by omega) allFive smaller)
    · push Not at allFive
      obtain ⟨v,near,notFive⟩ := allFive
      have profile := NativeTightEarBatch.outside_degrees R core geometry remaining.degrees
        remote remaining.isolated remaining.noShared F v near.ne.symm
      exact Or.inr (fun _ => ⟨v,near,profile.resolve_left notFive⟩)
  · exact Or.inr (fun h => (even h).elim)

end
end FourColor.NativeEvenEarWheelFrontier
