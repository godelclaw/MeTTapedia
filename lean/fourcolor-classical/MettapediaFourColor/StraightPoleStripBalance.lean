import MettapediaFourColor.StraightPoleRimPayment

/-!
# Euler forces a repair at disjoint large stars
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

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

variable (h : StripGuards R) {s e : W}
include geo h

theorem StripGuards.contradiction : False := by
  have lower := Finset.sum_le_sum (s := Fives G) fun p m =>
    pentagon_bill geo h (p := p) (Finset.mem_filter.mp m).2
  have per (a) (m : a ∈ LargeFaces G) :
      (∑ p ∈ Fives G, stripBill G p a) + 12 ≤ 2 * G.degree a := by
    have high : 7 ≤ G.degree a := (Finset.mem_filter.mp m).2
    obtain ⟨x,e⟩ := (G.degree_pos_iff_exists_adj a).mp (by omega)
    let d : G.Dart := ⟨(a,x),e⟩
    exact show (∑ p ∈ Fives G, stripBill G p a) + 12 ≤ 2 * G.degree a from
      strip_payment geo h d (n := G.degree a - 5) (show G.degree a = _ by omega) high
  have upper := Finset.sum_le_sum per
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_comm] at lower
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,← places] at upper
  have := h.balance
  omega

end
end FourColor.Augment.Local.Straight.Surround
