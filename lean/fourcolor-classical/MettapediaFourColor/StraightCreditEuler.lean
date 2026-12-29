import MettapediaFourColor.StraightCreditSeven
import MettapediaFourColor.StraightCreditLarger

/-!
# Demand on the large vertices with shared fees
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

open Port.Wheel Parallel Ternary
namespace Credit

variable {v : W}
open EndCount (QuietWings)

/-- One large vertex with k large neighbours can absorb at most
allowance k. This bound does not require an upper bound on the degree. -/
theorem long (d k : ℕ) (atLeast : 8 ≤ d)
    (wide : d = 8 → 2 ≤ k) (touch : d = 9 → 1 ≤ k) :
    29 * ((d : ℤ) - k) ≤ 57 * ((d : ℤ) - 6) + allowance k := by
  unfold allowance
  split_ifs <;> omega

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
  (no : ¬Supplies R)
include geo h noTurn quiet no

theorem upper (high : 7 ≤ G.degree v) :
    charge.net G v ≤ 57 * ((G.degree v : ℤ) - 6) + allowance (largeDegree G v) := by
  have bulk := Account.coarse geo charge ceiling h high
  by_cases seven : G.degree v = 7
  · have := seven_net geo h noTurn quiet no seven
    omega
  by_cases eight : G.degree v = 8 ∧ largeDegree G v < 2
  · have := eight_net_marked geo h high eight.1 (mt joint_iff.mpr (not_le.mpr eight.2))
    unfold allowance
    rw [ite_eq_left eight.2]
    omega
  by_cases nine : G.degree v = 9 ∧ largeDegree G v = 0
  · have := nine_net_alone geo h high nine.1 (mt large_iff.mpr (by omega))
    rw [nine.2,show allowance 0 = 62 by decide]
    omega
  exact bulk.trans (long _ _ (by omega) (by omega) (by omega))

theorem vertex (v : W) :
    charge.net G v + (if G.degree v = 5 then 57 else 0) ≤
      if 7 ≤ G.degree v then 57 * ((G.degree v : ℤ) - 6) + allowance (largeDegree G v)
      else 0 := by
  by_cases high : 7 ≤ G.degree v
  · have := upper geo h noTurn quiet no high
    split_ifs <;> omega
  have t := Account.low_net geo charge Credit.low h (v := v) (by omega)
  rw [show charge.unit = 57 by rfl] at t
  have := geo.minimum_degree v
  split_ifs <;> omega

/-- All payments cancel. Euler leaves 684 to be absorbed by the large vertices. -/
theorem demand :
    684 ≤ ∑ v ∈ LargeFaces G, allowance (largeDegree G v) := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun v _ => vertex geo h noTurn quiet no v
  rw [Finset.sum_add_distrib,Account.net_zero,zero_add,← Finset.sum_filter,
    ← Finset.sum_filter] at t
  change (∑ _v ∈ Fives G, (57 : ℤ)) ≤ ∑ v ∈ LargeFaces G, _ at t
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,← dirs] at t
  have := h.balance
  omega

theorem twelve : 12 ≤ (LargeFaces G).card := by
  have t := demand geo h noTurn quiet no
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v _ => allowance_max (largeDegree G v)
  rw [Finset.sum_const,nsmul_eq_mul] at b
  omega


end Credit

end
end FourColor.Augment.Local.Straight.Surround.Pay
