import MettapediaFourColor.NativeOddEarWheelContinuation
import MettapediaFourColor.NativeSingleSixEarFrontier

/-!
# Every surviving saturated ear child has two six-valent rim vertices

The uniform retained-hat operation closes odd all-five rims, while the
whole-wheel and single-six operations close the other monochromatic and
single-six cases. Thus every surviving actual child has two distinct
six-valent neighbours of its core. Strict induction remains explicit.
-/
namespace FourColor.NativeMixedEarFrontier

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
    ∃ v w,
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v ∧
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
      v ≠ w ∧ degree F.map v = 6 ∧ degree F.map w = 6 := by
  rcases NativeSingleSixEarFrontier.supplied R core geometry remote remaining odd F smaller
      with solved | profile
  · exact Or.inl solved
  rcases Nat.even_or_odd (threes R core).card with even | atOdd
  · exact Or.inr (profile.1 even)
  · by_cases five : ∀ v,
        (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v →
        degree F.map v = 5
    · have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry odd.le remaining
      exact Or.inl (NativeOddEarWheelContinuation.colourable R core geometry remaining.degrees
        remote remaining.isolated remaining.noShared F remaining.simple cases.2.2.2 atOdd
        (remaining.at_most_four.trans (by omega)) five smaller)
    · push Not at five
      obtain ⟨v,near,notFive⟩ := five
      have possibilities := NativeTightEarBatch.outside_degrees R core geometry remaining.degrees
        remote remaining.isolated remaining.noShared F v near.ne.symm
      have six := possibilities.resolve_left notFive
      obtain ⟨w,edge,distinct,alsoSix⟩ := profile.2 v near six
      exact Or.inr ⟨v,w,near,edge,distinct,six,alsoSix⟩

end
end FourColor.NativeMixedEarFrontier
