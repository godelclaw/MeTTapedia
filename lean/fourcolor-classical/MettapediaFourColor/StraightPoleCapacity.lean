import MettapediaFourColor.StraightPoleQuota

/-!
# Only large vertices with at most four large neighbours enter the new budget
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

def allowanceAt (m : ℕ) := 60 - quota m

def rimCapacity (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ v ∈ LargeFaces G, allowanceAt (largeDegree G v)

def sparseLarge (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter fun v => largeDegree G v ≤ 4

theorem quota_account (G : SimpleGraph W) [G.LocallyFinite] :
    rimCapacity G + (∑ v ∈ LargeFaces G, quota (largeDegree G v)) = 60 * (LargeFaces G).card := by
  rw [rimCapacity,← Finset.sum_add_distrib]
  calc
    _ = ∑ _v ∈ LargeFaces G, 60 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold allowanceAt quota
      split_ifs <;> omega
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]

theorem rimCapacity_limit (G : SimpleGraph W) [G.LocallyFinite] :
    rimCapacity G ≤ 23 * (sparseLarge G).card := by
  calc
    _ ≤ ∑ v ∈ LargeFaces G, if largeDegree G v ≤ 4 then 23 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold allowanceAt quota
      split_ifs <;> omega
    _ = _ := by rw [sparseLarge,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]

theorem rimCapacity_of_pairs (G : SimpleGraph W) [G.LocallyFinite]
    (pairs : ∀ i ∈ LargeFaces G, 2 ≤ largeDegree G i) :
    rimCapacity G ≤ 17 * (sparseLarge G).card := by
  calc
    _ ≤ ∑ v ∈ LargeFaces G, if largeDegree G v ≤ 4 then 17 else 0 := by
      refine Finset.sum_le_sum fun i m => ?_
      have := pairs i m
      unfold allowanceAt quota
      split_ifs <;> omega
    _ = _ := by rw [sparseLarge,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]

end
end FourColor.Augment.Local.Straight.Surround
