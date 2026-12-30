import MettapediaFourColor.StraightAngleSeven
import MettapediaFourColor.StraightAngleLarger

/-!
# The angle bound on the graph of large vertices
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

open EndCount (QuietWings)

/-- Each large neighbour reduces the number of paying spokes. At
seven we can already deduct five units for a third such neighbour. -/
def allowance (k : ℕ) : ℤ :=
  if k < 3 then 40 else min 35 (20 * (5 - (k : ℤ)))

theorem allowance_anti : Antitone allowance := by
  intro i j h
  unfold allowance
  split_ifs <;> omega

theorem allowance_max (k : ℕ) : allowance k ≤ 40 :=
  (allowance_anti (Nat.zero_le k)).trans (by decide)

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
  (no : ¬Supplies R)
include geo h noTurn quiet no

theorem large_net (high : 7 ≤ G.degree v) :
    net R v ≤ 40 * ((G.degree v : ℤ) - 6) + allowance (largeDegree G v) := by
  have bulk := bulk geo high
  by_cases seven : G.degree v = 7
  · have := seven_net geo h noTurn quiet no seven
    unfold sevenCap at this
    unfold allowance
    split_ifs <;> omega
  have := (net_offer geo high).trans (full_offer geo h high (by omega))
  unfold allowance
  split_ifs <;> omega

theorem vertex (v : W) :
    net R v + (if G.degree v = 5 then 40 else 0) ≤
      if 7 ≤ G.degree v then 40 * ((G.degree v : ℤ) - 6) + allowance (largeDegree G v)
      else 0 := by
  by_cases high : 7 ≤ G.degree v
  · have := large_net geo h noTurn quiet no high
    split_ifs <;> omega
  have t := low_net geo h (v := v) (by omega)
  have := geo.minimum_degree v
  split_ifs <;> omega

/-- The net over both ends of each edge is nonnegative. Euler leaves
480 to be absorbed by the large vertices. -/
theorem demand :
    480 ≤ ∑ v ∈ LargeFaces G, allowance (largeDegree G v) := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun v _ => vertex geo h noTurn quiet no v
  rw [Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter] at t
  change ∑ v, net R v + (∑ _v ∈ Fives G, (40 : ℤ)) ≤ ∑ v ∈ LargeFaces G, _ at t
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,← dirs] at t
  have := h.balance
  have := nonnegative geo h
  omega

theorem twelve : 12 ≤ (LargeFaces G).card := by
  have t := demand geo h noTurn quiet no
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v _ => allowance_max (largeDegree G v)
  rw [Finset.sum_const,nsmul_eq_mul] at b
  omega


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
