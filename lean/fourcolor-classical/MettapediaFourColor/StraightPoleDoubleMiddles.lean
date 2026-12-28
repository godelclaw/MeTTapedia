import MettapediaFourColor.StraightPoleEndWindows

/-!
# A signed bound for the joint end payments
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

def endLimit (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if shortPole G a ∨ quietRim G a then min (6 * G.degree a) (4 * G.degree a + 36)
  else 4 * G.degree a + 36

def doubleMiddles (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter (buried G)

def doubleEnds (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter (twinEnd G)

def endBudget (G : SimpleGraph W) [G.LocallyFinite] :=
  (∑ a ∈ LargeFaces G, endLimit G a) + 6 * (doubleMiddles G).card <
    6 * (Directions G).card + 72 + 6 * (doubleEnds G).card

variable (h : StripRules R)
include geo h

theorem end_limit (high : 7 ≤ G.degree a) :
    endBill G a + 36 ≤ endLimit G a := by
  by_cases small : shortPole G a
  · have prior := payment geo h.toLastRules high
    rw [excess,ite_eq_left (show G.degree a ≤ 8 ∧ ¬Touch G a from small)] at prior
    rw [endBill,ite_eq_left small,endLimit,ite_eq_left (Or.inl small)]
    have := small.1
    omega
  have crude : endBill G a + 36 ≤ 4 * G.degree a + 36 := by
    obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
    let d : G.Dart := ⟨(a,x),e⟩
    let n := G.degree a - 5
    have deg : G.degree a = n + 5 := (Nat.sub_add_cancel (by omega)).symm
    have bd : 3 * (endsAt G a).card + 2 * arrivals G a ≤ 2 * G.degree a :=
      end_bound geo h.toLastRules d deg high
    rw [endBill,ite_eq_right small]
    omega
  unfold endLimit
  split
  · rename_i ok
    have free := ok.resolve_left small
    have tall : 9 ≤ G.degree a := by
      by_contra! less
      exact small ⟨by omega,free.1⟩
    exact le_min (run_payment geo h tall free) crude
  exact crude

theorem ends_demand :
    6 * (Fives G).card + 6 * (doubleEnds G).card ≤
      (∑ a ∈ LargeFaces G, endBill G a) + 6 * (doubleMiddles G).card := by
  have cmp (p) (m : p ∈ Fives G) :
      6 + (if twinEnd G p then 6 else 0) ≤
        (∑ v ∈ LargeFaces G, endPay G p v) + (if buried G p then 6 else 0) := by
    by_cases t : twinEnd G p
    · have := twin_paid t
      rw [ite_eq_left t]; omega
    rw [ite_eq_right t]
    by_cases b : buried G p
    · rw [ite_eq_left b]; omega
    have := end_paid geo h (Finset.mem_filter.mp m).2 b
    omega
  have sum := Finset.sum_le_sum cmp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm,
    ← Finset.sum_filter,← Finset.sum_filter] at sum
  simp only [read_endBill,Finset.sum_const,smul_eq_mul] at sum
  rw [Nat.mul_comm 6, Nat.mul_comm 6, Nat.mul_comm 6]
  exact sum

theorem ends_gap : ¬endBudget G := by
  have total := ends_demand geo h
  have cost := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    end_limit geo h (a := a) (Finset.mem_filter.mp m).2
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cost
  have := h.balance
  unfold endBudget
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
