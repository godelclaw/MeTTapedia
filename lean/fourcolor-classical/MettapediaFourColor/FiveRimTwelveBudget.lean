import MettapediaFourColor.FiveRimTwelveWheel
import MettapediaFourColor.MatchedWheelOddBudget

/-!
# Euler pays the exceptional twelve-wheel's original odd budget

A twelve-valent hub contributes minus six to spherical curvature. Every
other source degree is five or six, so exactly eighteen original vertices
are odd. Removing twelve odd petals and charging six actual shared free
vertices returns the native twelve-odd domain.
-/
namespace FourColor.FiveRimTwelveBudget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (arity : G.degree d.fst = 12)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

include sphere arity degrees in
theorem source_eighteen : (MatchedWheelOddBudget.originalOdd (G := G)).card = 18 := by
  have terms (v : V) : (6 - (G.degree v : ℤ)) =
      (if Odd (G.degree v) then (1 : ℤ) else 0) - (if v = d.fst then 6 else 0) := by
    by_cases same : v = d.fst
    · rw [same,arity]
      norm_num
    · rcases degrees v same with five | six
      · norm_num [five,same]
      · norm_num [six,same]
  have count : (∑ v : V, if Odd (G.degree v) then (1 : ℤ) else 0) =
      ((MatchedWheelOddBudget.originalOdd (G := G)).card : ℤ) := by
    simpa only [MatchedWheelOddBudget.originalOdd] using
      (Finset.sum_boole (R := ℤ) (fun v : V => Odd (G.degree v)) Finset.univ)
  have coreSum : (∑ v : V, if v = d.fst then (6 : ℤ) else 0) = 6 := by simp
  have sum : (∑ v : V, (6 - (G.degree v : ℤ))) =
      ((MatchedWheelOddBudget.originalOdd (G := G)).card : ℤ) - 6 := by
    calc
      _ = ∑ v : V, ((if Odd (G.degree v) then (1 : ℤ) else 0) -
          (if v = d.fst then 6 else 0)) :=
        Finset.sum_congr rfl (fun v _ => terms v)
      _ = _ := by rw [Finset.sum_sub_distrib,count,coreSum]
  have curvature := SphericalSixStarSupply.curvature G rotation sphere
  rw [curvature] at sum
  omega

end
end FourColor.FiveRimTwelveBudget
