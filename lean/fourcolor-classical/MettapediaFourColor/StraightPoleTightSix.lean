import MettapediaFourColor.StraightPoleForty
import MettapediaFourColor.StraightPoleCapacity

/-!
# The equality case of the forty-unit bound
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


open Port.Wheel

/-- Conditions on one triangulation left by the wheel and arc repairs. -/
structure Guards (R : Data G) : Prop where
  cov : Covered G
  guard : Protected G
  stop : NoCap G
  alone : ApartBare G
  closed : NoOpen R
  shut : ¬ HasWindow R
  bad : ∀ v, 7 ≤ G.degree v → ¬Touch G v → ¬FitsRim R v
  balance : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12

def AtForty (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ v, 7 ≤ G.degree v → saved G v = 40 ∧ largeDegree G v ≤ 1

variable (h : Guards R)

include geo h

theorem forty_point (large : 7 ≤ G.degree v) : 40 ≤ saved G v :=
  save_forty geo h.stop h.alone h.cov h.guard h.closed large (h.bad v large)

theorem forty_quota (large : 7 ≤ G.degree v) : quota (largeDegree G v) ≤ saved G v :=
  save_quota geo h.cov h.guard h.closed h.shut large (h.bad v large)

theorem six_tight (few : (LargeFaces G).card ≤ 6) : AtForty G := by
  have cap := save_budget geo h.cov h.balance
  have lb : ∀ i ∈ LargeFaces G, 40 ≤ saved G i :=
    fun i m => forty_point geo h (Finset.mem_filter.mp m).2
  have eq : ∑ i ∈ LargeFaces G, saved G i = ∑ _i ∈ LargeFaces G, 40 := by
    refine le_antisymm ?_ (Finset.sum_le_sum lb)
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
    omega
  intro v large
  have m : v ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,large⟩
  have exact40 := (Finset.sum_eq_sum_iff_of_le lb).mp eq.symm v m
  have allowance := forty_quota geo h large
  refine ⟨exact40.symm,?_⟩
  unfold quota at allowance
  split_ifs at allowance <;> omega

end
end FourColor.Augment.Local.Straight.Surround
