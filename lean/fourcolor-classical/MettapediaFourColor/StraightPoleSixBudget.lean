import MettapediaFourColor.StraightPoleSixReceived

/-!
# Counting the same shared sites at the two ends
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


include geo in
theorem six_payments (cov : Covered G) (free : NoTriangle G) :
    6 * (holes G).card ≤ ∑ v ∈ LargeFaces G, (∑ y ∈ G.neighborFinset v, tokenAt G v y) := by
  classical
  have separate : (holes G : Set W).PairwiseDisjoint (fun x => G.neighborFinset x) := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro z zp zq
    exact ne (one_bare geo cov free (mem_holes.mp hp) (mem_holes.mp hq)
      ((G.mem_neighborFinset _ _).mp zp).symm ((G.mem_neighborFinset _ _).mp zq).symm)
  have pay := Finset.sum_le_sum (s := holes G) fun p m =>
    six_received geo cov free (mem_holes.mp m)
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm,← Finset.sum_biUnion separate] at pay
  refine pay.trans (le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ?_)
  unfold received
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v m
  rw [← Finset.sum_filter]
  have eq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
    ext x
    simp
  exact le_of_eq (congrArg (fun s : Finset W => ∑ y ∈ s, tokenAt G v y) eq)

include geo in
theorem six_budget (cov : Covered G) (free : NoTriangle G) :
    6 * (holes G).card ≤ ∑ v ∈ LargeFaces G, allowance G v :=
  (six_payments geo cov free).trans (Finset.sum_le_sum fun _ m =>
    token_upper geo cov free (Finset.mem_filter.mp m).2)

end
end FourColor.Augment.Local.Straight.Surround
