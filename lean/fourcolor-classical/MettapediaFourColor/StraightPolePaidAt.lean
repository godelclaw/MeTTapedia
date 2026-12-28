import MettapediaFourColor.StraightPolePaidProfile
import MettapediaFourColor.StraightPoleFee

/-!
# The only possible deficits come from isolated degrees eight to fourteen
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

def rate (d : ℕ) := min (2 * (d/2)) (min (18 - d) (36 + 3*(d/2) - 4*d))

def charge (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  if 8 ≤ G.degree v ∧ ¬Touch G v then rate (G.degree v) else 0

def deficit [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ v ∈ LargeFaces G, charge G v

theorem rate_bound (d f t : ℕ) (neutral : f + 6 ≤ d) (half : 2 * f ≤ d)
    (pair : t ≤ 2 * (d / 2)) (paid : 3 * f + t ≤ 2 * d) :
    6 * f + t + 36 ≤ 6 * d + rate d := by
  unfold rate
  omega

include geo in
theorem paid_at (cov : Covered G) (thin : Sparse G) (free : NoTriangle G)
    (high : 7 ≤ G.degree v)
    (noGap : ∀ {p y q}, G.Adj v p → G.Adj v y → G.Adj v q → G.Adj y p → G.Adj y q →
      p ≠ q → G.degree p = 5 → G.degree y = 6 → G.degree q = 5 → False)
    (lone : G.degree v < (rim_fives G v).card + 6 → ¬Touch G v)
    (bad : ∀ x, ¬FitsRim R x) (noHot : ¬HotRim R v) :
    6 * (rim_fives G v).card + outlay G v + 36 ≤ 6 * G.degree v + charge G v := by
  have cap : outlay G v ≤ allowance G v := token_upper geo cov free high
  by_cases touch : Touch G v
  · have h : (rim_fives G v).card + 6 ≤ G.degree v :=
      le_of_not_gt fun t => lone t touch
    simp only [allowance,touch,↓reduceIte] at cap
    omega
  simp only [allowance,touch,↓reduceIte] at cap
  by_cases d : G.degree v = 7
  · rw [isolated_empty bad d touch,Finset.card_empty]
    omega
  have wide : 8 ≤ G.degree v := by omega
  have low : ∀ {y}, G.Adj v y → G.degree y ≤ 6 :=
    fun e => le_of_not_gt fun h => touch ⟨_,e,h⟩
  have no := apart_no_fan geo cov thin high (free v high)
  have miss : ¬Seven G v := fun h => d h.1
  have cold := (low_profile geo low noGap no high miss).2
  obtain ⟨half,pay⟩ := paid_profile geo cov free low noGap no high
  rw [charge,ite_eq_left ⟨wide,touch⟩]
  exact rate_bound _ _ _ (le_of_not_gt fun h => noHot (cold h)) half cap pay

end
end FourColor.Augment.Local.Straight.Surround
