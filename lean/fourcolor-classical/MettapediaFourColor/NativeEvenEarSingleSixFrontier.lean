import MettapediaFourColor.NativeEvenEarSingleSixContinuation
import MettapediaFourColor.NativeEvenEarWheelFrontier

/-!
# Remaining even ear children have at least two six-valent neighbours

All-five rims close through the whole-wheel operation. A unique six-valent
rim neighbour closes through the supplied adjacent-tip fan, chosen from
actual child geometry. Thus every surviving even branch has two distinct
six-valent neighbours. No recursive hypothesis is discharged here.
-/
namespace FourColor.NativeEvenEarSingleSixFrontier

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
    (Even (threes R core).card → ∃ v w,
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v ∧
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
      v ≠ w ∧ degree F.map v = 6 ∧ degree F.map w = 6) := by
  rcases NativeEvenEarWheelFrontier.supplied R core geometry remote remaining odd F smaller
      with solved | pending
  · exact Or.inl solved
  by_cases even : Even (threes R core).card
  · obtain ⟨tip,near,atSix⟩ := pending even
    by_cases another : ∃ v,
        (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v ∧
          v ≠ tip ∧ degree F.map v = 6
    · obtain ⟨v,edge,distinct,six⟩ := another
      exact Or.inr (fun _ => ⟨tip,v,near,edge,distinct.symm,atSix,six⟩)
    · have others (v : F.Vertex)
          (edge : (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v)
          (away : v ≠ tip) : degree F.map v = 5 := by
        have profile := NativeTightEarBatch.outside_degrees R core geometry remaining.degrees
          remote remaining.isolated remaining.noShared F v edge.ne.symm
        exact profile.resolve_right (fun six => another ⟨v,edge,away,six⟩)
      have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry odd.le remaining
      exact Or.inl (NativeEvenEarSingleSixContinuation.colourable R core geometry
        remaining.degrees remote remaining.isolated remaining.noShared F remaining.simple
        cases.2.2.2 even remaining.at_most_four tip near atSix others smaller)
  · exact Or.inr (fun h => (even h).elim)

end
end FourColor.NativeEvenEarSingleSixFrontier
