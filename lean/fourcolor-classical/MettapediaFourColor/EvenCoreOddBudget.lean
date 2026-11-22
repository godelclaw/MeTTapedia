import MettapediaFourColor.FiveRimEvenBudget

/-!
# Euler bounds odd vertices below an even exceptional core

Every noncore degree is at most six, so each odd vertex consumes at
least one unit of positive curvature. An even core of degree twice m
plus six contributes minus twice m. Low even vertices consume curvature
without adding odd vertices; they do not invalidate the bound.
-/
namespace FourColor.EvenCoreOddBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (core : V) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (arity : G.degree core = 2 * m + 6)
  (upper : ∀ v, v ≠ core → G.degree v ≤ 6)

include sphere arity upper in
theorem supplied : (MatchedWheelOddBudget.originalOdd (G := G)).card ≤ 2 * m + 12 := by
  have notOdd : ¬ Odd (2 * m + 6) := by rintro ⟨k,equal⟩; omega
  have terms (v : V) : (if Odd (G.degree v) then (1 : ℤ) else 0) ≤
      (6 - (G.degree v : ℤ)) + (if v = core then 2 * (m : ℤ) else 0) := by
    by_cases same : v = core
    · rw [same,arity,ite_eq_right notOdd,ite_eq_left rfl]
      omega
    · have bound := upper v same
      rw [ite_eq_right same,add_zero]
      by_cases odd : Odd (G.degree v)
      · rw [ite_eq_left odd]
        have parity := Nat.odd_iff.mp odd
        omega
      · rw [ite_eq_right odd]
        omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  have counted : (∑ v : V, if Odd (G.degree v) then (1 : ℤ) else 0) =
      ((MatchedWheelOddBudget.originalOdd (G := G)).card : ℤ) := by
    simpa only [MatchedWheelOddBudget.originalOdd] using
      (Finset.sum_boole (R := ℤ) (fun v : V => Odd (G.degree v)) Finset.univ)
  rw [counted,Finset.sum_add_distrib,SphericalSixStarSupply.curvature G rotation sphere] at total
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at total
  omega

end
end FourColor.EvenCoreOddBudget
