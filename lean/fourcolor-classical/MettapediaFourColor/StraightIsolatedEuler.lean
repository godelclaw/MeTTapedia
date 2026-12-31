import MettapediaFourColor.StraightIsolatedDebit
import MettapediaFourColor.StraightPoleSixUnits

/-!
# Euler obstruction from the local accounts
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


open Incidence
open Classical in
theorem arrivals_sum (G : SimpleGraph W) [G.LocallyFinite] :
    ∑ a ∈ LargeFaces G, arrivals G a =
      ∑ p ∈ holes G, ∑ a ∈ LargeFaces G, if Via G p a then 1 else 0 := by
  rw [Finset.sum_comm]
  simp [arrivals,Finset.sum_boole]

include geo
variable (h : StripRules R)

include h in
theorem arrivals_bill :
    3 * (holes G).card ≤ ∑ a ∈ LargeFaces G, arrivals G a := by
  classical
  rw [arrivals_sum,mul_comm,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨f,b⟩ := mem_holes.mp hp
  have t := six_units geo h.toLastRules f
  have e (a) (ha : a ∈ LargeFaces G) :
      Incidence.pay G p a = 2 * (if Via G p a then 1 else 0) := by
    have no : ¬ G.Adj a p := fun l => b ⟨a,l.symm,(Finset.mem_filter.mp ha).2⟩
    simp [Incidence.pay,no,b]
  rw [Finset.sum_congr rfl e,← Finset.mul_sum] at t
  omega

include h in
theorem necessary_surplus (flow : W → ℤ) (allow : W → ℕ)
    (enough : 0 ≤ ∑ v, flow v)
    (low : ∀ v, G.degree v ≤ 6 → flow v + unpaid G v ≤ 0)
    (paid : ∀ a, 7 ≤ G.degree a → flow a + 12 * arrivals G a + 216 ≤ 36 * G.degree a + allow a) :
    432 ≤ ∑ a ∈ LargeFaces G, allow a := by
  classical
  have local_bound (v : W) :
      flow v + (if G.degree v = 5 then 36 else 0) -
        (if G.degree v = 5 ∧ ¬ Touch G v then 36 else 0) ≤
          if 7 ≤ G.degree v then
            36 * ((G.degree v : ℤ) - 6) - 12 * arrivals G v + allow v else 0 := by
    by_cases large : 7 ≤ G.degree v
    · have := paid v large
      split_ifs <;> omega
    have q := low v (by omega)
    rw [unpaid] at q
    by_cases b : Touch G v <;> simp only [b,ite_eq_right large] at * <;> split_ifs at * <;>
      first | omega | simp_all
  have t := Finset.sum_le_sum (s := Finset.univ) fun v _ => local_bound v
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter,← Finset.sum_filter,← Finset.filter_filter] at t
  change ∑ v, flow v + (∑ _v ∈ Fives G, (36 : ℤ)) - (∑ _v ∈ holes G, (36 : ℤ)) ≤
    ∑ v ∈ LargeFaces G, _ at t
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,
    ← Nat.cast_sum,← dirs] at t
  have := h.balance
  have := arrivals_bill geo h
  omega


include h in
theorem shortage_of_payments (flow : W → ℤ)
    (enough : 0 ≤ ∑ v, flow v)
    (low : ∀ v, G.degree v ≤ 6 → flow v + unpaid G v ≤ 0)
    (paid : ∀ a, 7 ≤ G.degree a → flow a + 12 * arrivals G a + 216 ≤ 36 * G.degree a) :
    False := by
  have t := necessary_surplus geo h flow (fun _ => 0) enough low
    (by simpa only [Nat.cast_zero,add_zero] using paid)
  simp at t

variable (apart : Independent G) (safe : PairChecks R)

include h apart safe in
theorem shortage
    (paid : ∀ a, 7 ≤ G.degree a → net R a + 12 * arrivals G a + 216 ≤ 36 * G.degree a) :
    False :=
  shortage_of_payments geo h (net R) (nonnegative geo apart safe)
    (fun _ => payment geo apart safe) paid

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
