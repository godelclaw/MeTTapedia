import MettapediaFourColor.StraightRebateBound

/-!
# Euler forces at least fifteen high vertices
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

open View

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

open EndCount (QuietWings)

/-- At most one receipt per low neighbour. The bound is strongest at
degree seven, since every extra degree costs more than a receipt. -/
def allowance (k : ℕ) : ℤ :=
  min 3288 (10440 - 2040 * (k : ℤ))

theorem allowance_anti : Antitone allowance := by
  intro i j h
  unfold allowance
  omega

theorem allowance_max (k : ℕ) : allowance k ≤ 3288 := min_le_left _ _

variable (h : Guards R) (last : LastRules R) (nt : ¬SoleTurn G) (quiet : QuietWings G)
  (no : ¬Supplies R) (uniq : Singles.Unique G)
include geo h last nt quiet no uniq

theorem high_net (high : 7 ≤ G.degree v) :
    net R v ≤ 3840 * ((G.degree v : ℤ) - 6) + allowance (largeDegree G v) := by
  have bulk := bulk geo (h.checks geo).paired high
  have := limit geo h last nt quiet no uniq high
  unfold allowance
  omega

variable (tip : NoCrown R)
include tip

theorem vertex (v : W) :
    net R v + (if G.degree v = 5 then 3840 else 0) ≤
      if 7 ≤ G.degree v then 3840 * ((G.degree v : ℤ) - 6) + allowance (largeDegree G v)
      else 0 := by
  by_cases high : 7 ≤ G.degree v
  · have := high_net geo h last nt quiet no uniq high
    split_ifs <;> omega
  have t := payment geo (h.checks geo).paired tip (v := v) (by omega)
  have := geo.minimum_degree v
  split_ifs <;> omega

/-- The net over both ends of each edge is nonnegative. Euler leaves
46080 to be absorbed by the large vertices. -/
theorem demand :
    46080 ≤ ∑ v ∈ LargeFaces G, allowance (largeDegree G v) := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun v _ => vertex geo h last nt quiet no uniq tip v
  rw [Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter] at t
  change ∑ v, net R v + (∑ _v ∈ Fives G, (3840 : ℤ)) ≤ ∑ v ∈ LargeFaces G, _ at t
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,← dirs] at t
  have := h.balance
  have := nonnegative geo (h.checks geo).paired h
  omega

theorem fifteen : 15 ≤ (LargeFaces G).card := by
  have t := demand geo h last nt quiet no uniq tip
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v _ => allowance_max (largeDegree G v)
  rw [Finset.sum_const,nsmul_eq_mul] at b
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
