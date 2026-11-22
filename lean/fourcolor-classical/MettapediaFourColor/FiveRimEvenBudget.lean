import MettapediaFourColor.FiveRimMatchedWheel
import MettapediaFourColor.MatchedWheelOddBudget

/-!
# Euler's joint account for an even exceptional wheel

A core of degree twice m plus six contributes minus twice m to
spherical curvature. Every other source degree is five or six, giving
exactly twice m plus twelve original odd vertices. The quotient removes
all odd petals and charges only the actual shared free attachments.
-/
namespace FourColor.FiveRimEvenBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (arity : G.degree d.fst = 2 * m + 6)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

include sphere arity degrees in
theorem source_odd : (MatchedWheelOddBudget.originalOdd (G := G)).card = 2 * m + 12 := by
  have notOdd : ¬ Odd (2 * m + 6) := by rintro ⟨k,equal⟩; omega
  have terms (v : V) : (6 - (G.degree v : ℤ)) =
      (if Odd (G.degree v) then (1 : ℤ) else 0) - (if v = d.fst then 2 * (m : ℤ) else 0) := by
    by_cases same : v = d.fst
    · rw [same,arity]
      rw [ite_eq_right notOdd,ite_eq_left rfl]
      omega
    · rcases degrees v same with five | six
      · norm_num [five,same]
      · norm_num [six,same]
  have count : (∑ v : V, if Odd (G.degree v) then (1 : ℤ) else 0) =
      ((MatchedWheelOddBudget.originalOdd (G := G)).card : ℤ) := by
    simpa only [MatchedWheelOddBudget.originalOdd] using
      (Finset.sum_boole (R := ℤ) (fun v : V => Odd (G.degree v)) Finset.univ)
  have coreSum : (∑ v : V, if v = d.fst then (2 * (m : ℤ)) else 0) = 2 * (m : ℤ) := by simp
  have sum : (∑ v : V, (6 - (G.degree v : ℤ))) =
      ((MatchedWheelOddBudget.originalOdd (G := G)).card : ℤ) - 2 * (m : ℤ) := by
    calc
      _ = ∑ v : V, ((if Odd (G.degree v) then (1 : ℤ) else 0) -
          (if v = d.fst then 2 * (m : ℤ) else 0)) := Finset.sum_congr rfl (fun v _ => terms v)
      _ = _ := by rw [Finset.sum_sub_distrib,count,coreSum]
  have curvature := SphericalSixStarSupply.curvature G rotation sphere
  rw [curvature] at sum
  omega

end
end FourColor.FiveRimEvenBudget
