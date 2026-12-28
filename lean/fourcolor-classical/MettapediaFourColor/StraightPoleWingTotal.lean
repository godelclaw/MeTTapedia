import MettapediaFourColor.StraightPoleWingCapacity

/-!
# Every sent request is counted once among the large receivers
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

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace EndCount
open scoped Classical

theorem conserved (quiet : QuietWings G) :
    ∑ a ∈ LargeFaces G, outward G a = ∑ a ∈ LargeFaces G, inward G a := by
  classical
  have f : ∑ a ∈ LargeFaces G, outward G a = ∑ a, outward G a := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a m off
    refine Finset.sum_eq_zero fun b _ => ?_
    exact ite_eq_right fun h : Push G a b => off (Finset.mem_filter.mpr ⟨m,h.1.ge⟩)
  have g : ∑ b ∈ LargeFaces G, inward G b = ∑ b, inward G b := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro b m off
    refine Finset.sum_eq_zero fun a _ => ?_
    exact ite_eq_right fun h : Push G a b => off (Finset.mem_filter.mpr ⟨m,quiet.higher h⟩)
  rw [f,g]
  have nbr (x) : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by ext; simp
  simp only [inward,outward,nbr,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by rw [adj_comm]

def excess (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, bonus (G.degree a)

include geo in
theorem saved (quiet : QuietWings G) :
    2 * (LargeFaces G).card + excess G ≤ 3 * tollTotal G := by
  have ag := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    net_large geo quiet (show 7 ≤ G.degree a from (Finset.mem_filter.mp m).2)
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,
    conserved quiet] at ag
  unfold tollTotal excess
  omega

theorem toll_le_twice (G : SimpleGraph W) [G.LocallyFinite] :
    tollTotal G ≤ 2 * surplus G := by
  rw [tollTotal,surplus,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => Nat.sub_le _ _

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
