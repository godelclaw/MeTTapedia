import MettapediaFourColor.NativeOddEarSingleSixContinuation
import MettapediaFourColor.NativeEvenEarSingleSixFrontier

/-!
# No surviving saturated ear child has exactly one six-valent neighbour

Even all-five and single-six rims close through the supplied wheel and
adjacent-tip operations. Odd single-six rims close through the uniform
closed fan and its actual exterior component exchange. A surviving odd
rim is therefore all five-valent or has two distinct six-valent neighbours;
every surviving even rim has two. Strict induction remains explicit.
-/
namespace FourColor.NativeSingleSixEarFrontier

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
    ((Even (threes R core).card → ∃ v w,
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v ∧
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
      v ≠ w ∧ degree F.map v = 6 ∧ degree F.map w = 6) ∧
    ∀ v, (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v →
      degree F.map v = 6 → ∃ w,
        (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
          v ≠ w ∧ degree F.map w = 6) := by
  rcases NativeEvenEarSingleSixFrontier.supplied R core geometry remote remaining odd F smaller
      with solved | evenTwo
  · exact Or.inl solved
  by_cases pairs : ∀ v,
      (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v →
      degree F.map v = 6 → ∃ w,
        (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) w ∧
          v ≠ w ∧ degree F.map w = 6
  · exact Or.inr ⟨evenTwo,pairs⟩
  · push Not at pairs
    obtain ⟨tip,near,atSix,alone⟩ := pairs
    have others (v : F.Vertex)
        (edge : (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v)
        (away : v ≠ tip) : degree F.map v = 5 := by
      have profile := NativeTightEarBatch.outside_degrees R core geometry remaining.degrees
        remote remaining.isolated remaining.noShared F v edge.ne.symm
      exact profile.resolve_right (fun six => alone v edge away.symm six)
    rcases Nat.even_or_odd (threes R core).card with even | atOdd
    · obtain ⟨v,w,edgeV,edgeW,distinct,sixV,sixW⟩ := evenTwo even
      have first : v = tip := by by_contra different; have five := others v edgeV different; omega
      have second : w = tip := by by_contra different; have five := others w edgeW different; omega
      exact (distinct (first.trans second.symm)).elim
    · have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry odd.le remaining
      exact Or.inl (NativeOddEarSingleSixContinuation.colourable R core geometry remaining.degrees
        remote remaining.isolated remaining.noShared F remaining.simple cases.2.2.2 atOdd
        remaining.at_most_four tip near atSix others smaller)

end
end FourColor.NativeSingleSixEarFrontier
