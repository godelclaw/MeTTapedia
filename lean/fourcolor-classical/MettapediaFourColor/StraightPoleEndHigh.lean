import MettapediaFourColor.StraightPoleEndOwing

/-!
# A second bound from the number of pentagons and the number of large faces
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
include geo in
theorem twice_loss (h : Guards R) (blocked : ¬SmallMove geo)
    (rule : Closes G) : 2 * ∑ p ∈ low G, loss G p ≤ 3 * (Fives G).card := by
  have eq : (Fives G).filter (· ∈ low G) = low G := by
    ext x
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_low.mp m).1.1⟩
  have all := Finset.sum_le_sum (s := Fives G) fun x hx =>
    balance_loss geo h blocked rule (x := x) (Finset.mem_filter.mp hx).2
  have same : ∑ x ∈ Fives G, owing G x = ∑ x ∈ Fives G, outlay G x := Finset.sum_comm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,eq,same,Finset.sum_const,smul_eq_mul,mul_comm _ 3] at all
  omega

def toll (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  2 * spare G p - 3 * (G.degree p - 7)

def tollTotal (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ p ∈ LargeFaces G, toll G p

include geo in
theorem toll_value (large : 7 ≤ G.degree a) :
    toll G a + 3 * G.degree a = 2 * spare G a + 21 := by
  have := (capacity geo large).2
  unfold toll
  omega

include geo in
theorem high_budget (h : Guards R) (blocked : ¬SmallMove geo) (double : ¬DoubleMove geo) :
    60 + tollTotal G + 2 * isolated G ≤
      3 * (LargeFaces G).card + 2 * (sixTotal G + hotLoss G) := by
  have total := Finset.sum_congr (s₁ := LargeFaces G) rfl
    (fun p m => toll_value geo (a := p) (Finset.mem_filter.mp m).2)
  have places : (Directions G).card = ∑ a ∈ LargeFaces G, G.degree a := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,← places] at total
  have f := twice_loss geo h blocked (close_or_move geo h (branch_leaf geo h blocked) double)
  have b := budget geo h
  have := h.balance
  unfold surplus at b
  unfold tollTotal
  omega


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
