import MettapediaFourColor.StraightRelayDebit
import MettapediaFourColor.StraightRelayPairs

/-! # Euler forces adjacent fives or contacts at seven, eight or nine -/

namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y z a b c e t p q r s : W} [Fintype W]
  (geo : WheelGeometricDomain.Data R) (h : StripRules R)

namespace Relay

omit [Fintype W] in
theorem sends_ten (z : W) :
    (if G.degree z = 5 ∧ Touch G z then 10 else 0) ≤ largeDegree G z * direct G z := by
  by_cases f : G.degree z = 5 ∧ Touch G z
  · have := large_iff.mpr f.2
    rw [ite_eq_left f,direct,ite_eq_left f.1]
    split
    · next j => have := joint_iff.mpr j; omega
    omega
  rw [ite_eq_right f]
  exact Nat.zero_le _

include h in
theorem all_bills : 10 * (Fives G).card +
    (∑ a ∈ LargeFaces G, ∑ z ∈ G.neighborFinset a, sent G a z) ≤
    ∑ a ∈ LargeFaces G, ∑ z ∈ G.neighborFinset a, bill G a z := by
  have straight := Finset.sum_le_sum (s := Finset.univ) fun z _ => sends_ten (G := G) z
  have both : Finset.univ.filter (fun z => G.degree z = 5 ∧ Touch G z) =
      (Fives G).filter (Touch G) := by simp [Fives, Finset.filter_filter]
  rw [← Finset.sum_filter, both, Finset.sum_const, smul_eq_mul,← BareRim.across] at straight
  have bare := Finset.sum_le_sum (s := Finset.univ) fun z _ => BareRim.pay_enough h z
  rw [BareRim.five_marks,← BareRim.across] at bare
  have part := Finset.card_filter_add_card_filter_not (s := Fives G) (p := Touch G)
  unfold holes at bare
  simp only [bill,load,Finset.sum_add_distrib]
  rw [total]
  omega

def margin (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if 10 ≤ G.degree a then
    6 * (G.degree a - 10) + ∑ z ∈ G.neighborFinset a, creditAt G z
  else 0

def reserve (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, margin G a

include geo h
theorem budget (high : 7 ≤ G.degree a) :
    (∑ z ∈ G.neighborFinset a, bill G a z) + 60 + margin G a ≤
      10 * G.degree a + (∑ z ∈ G.neighborFinset a, sent G a z) + risk G a +
        2 * closePairs G a + 2 * (∑ z ∈ G.neighborFinset a, lost G z) := by
  unfold margin
  split
  · have := half geo high
    have := upper geo h high
    omega
  rw [add_zero]
  exact estimate geo h high

theorem required : 120 + reserve G ≤ burden G + 4 * partners G := by
  have places : (Directions G).card = ∑ a ∈ LargeFaces G, G.degree a := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  have tally := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    budget geo h (a := a) (Finset.mem_filter.mp m).2
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at tally
  have := all_bills h
  have := h.balance
  have := two_per_end geo
  unfold reserve burden
  omega

theorem scarcity : 120 + reserve G ≤ 14 * (sites G).card + 4 * partners G :=
  (required geo h).trans (Nat.add_le_add_right (limit_sum geo) _)

theorem nine_sites (sep : Separate G) : 9 ≤ (sites G).card := by
  have t := scarcity geo h
  rw [none sep] at t
  omega

end Relay
end
end FourColor.Augment.Local.Straight.Surround
