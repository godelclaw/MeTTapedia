import MettapediaFourColor.StraightPoleRingBranch

/-!
# An Euler budget supported only on the branching faces
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

def capacity (d : ℕ) := 6 - (d+2)/3

def budget (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  ∑ v ∈ branches G, capacity (G.degree v)

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}
    (cov : Covered G) (sparse : Sparse G)

theorem low_budget (few : (branches G).card ≤ 3) : budget G < 12 := by
  have t := Finset.sum_le_sum (s := branches G) (fun v m =>
    show capacity (G.degree v) ≤ 3 by
      have := (mem_branches.mp m).1
      unfold capacity
      omega)
  rw [Finset.sum_const,smul_eq_mul] at t
  unfold budget
  omega

include geo cov sparse
open Classical in
theorem branch_cost (h : 7 ≤ G.degree v) (free : NoTriangle G) (bad : ¬Seven G v) :
    (∑ p ∈ rim_fives G v, share G p) + 12 ≤
      2 * G.degree v + 2 * (if Fork G v then capacity (G.degree v) else 0) := by
  split
  · have t := third_bound geo h (apart_no_fan geo cov sparse h (free v h))
    have s := Finset.sum_le_sum (s := rim_fives G v) (fun p _ =>
      show share G p ≤ 2 by unfold share; split <;> omega)
    rw [Finset.sum_const,smul_eq_mul] at s
    unfold capacity
    omega
  next nf => exact single_total geo cov nf sparse h bad

theorem budget_rule (short : NoShort G) (room : budget G < 12)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    ∃ v, Seven G v := by
  classical
  by_contra fail
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v a =>
    branch_cost geo cov sparse (v := v) (Finset.mem_filter.mp a).2 short.free
      (fun t => fail ⟨v,t⟩)
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← places] at b
  rw [budget,branches,Finset.sum_filter] at room
  have good := covered_total (G := G) (fun _ => touching geo cov short)
  omega

end
end FourColor.Augment.Local.Straight.Surround
