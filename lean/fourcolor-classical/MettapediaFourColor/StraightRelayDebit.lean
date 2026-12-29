import MettapediaFourColor.StraightRelaySparse

/-! # A budget for all large vertices at once -/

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

/-- The remaining possible excess at one vertex, in tenths. -/
def risk (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if Touch G a ∧ (rim_fives G a).Nonempty then
    2 * G.degree a + 4 * (rim_fives G a).card + 60 -
      (10 * G.degree a + 2 * closePairs G a + ∑ z ∈ G.neighborFinset a, creditAt G z)
  else 0

def burden (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, risk G a

def exposed (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  G.degree a ≤ 9 ∧ Touch G a ∧ (rim_fives G a).Nonempty

def sites (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter (exposed G)

include geo
omit [Fintype W] in
theorem risk_limit [Finite W] (high : 7 ≤ G.degree a) :
    risk G a ≤ if exposed G a then
      (if G.degree a = 7 then 14 else if G.degree a = 8 then 10 else 2) else 0 := by
  have limit := half geo high
  by_cases has : Touch G a ∧ (rim_fives G a).Nonempty
  · have step : 2 ≤ ∑ z ∈ G.neighborFinset a, creditAt G z := by
      obtain ⟨b,e,d⟩ := has.1
      have m := Finset.single_le_sum (f := creditAt G) (fun _ _ => Nat.zero_le _)
        (G.mem_neighborFinset a b |>.mpr e)
      simpa [creditAt,d] using m
    simp only [risk,exposed,has,ite_true,and_true]
    split_ifs <;> omega
  rw [risk,ite_eq_right has]
  exact Nat.zero_le _

theorem limit_sum : burden G ≤ 14 * (sites G).card := by
  have each (a) (m : a ∈ LargeFaces G) : risk G a ≤ if exposed G a then 14 else 0 := by
    have := risk_limit geo (Finset.mem_filter.mp m).2
    split_ifs at * <;> omega
  have bound := Finset.sum_le_sum each
  rw [← Finset.sum_filter, Finset.sum_const,smul_eq_mul,Nat.mul_comm] at bound
  exact bound

include h
theorem estimate (high : 7 ≤ G.degree a) :
    (∑ z ∈ G.neighborFinset a, bill G a z) + 60 ≤
      10 * G.degree a + (∑ z ∈ G.neighborFinset a, sent G a z) + risk G a +
        2 * closePairs G a + 2 * (∑ z ∈ G.neighborFinset a, lost G z) := by
  have u := upper geo h high
  by_cases any : (rim_fives G a).Nonempty
  · by_cases near : Touch G a
    · rw [risk,ite_eq_left (And.intro near any)]
      omega
    by_cases small : G.degree a ≤ 8
    · have sparse := Incidence.sparse_small geo h.toLastRules high small near
      have := Finset.card_pos.mpr any
      omega
    by_cases n : G.degree a = 9
    · have := nine geo h n near
      omega
    have := half geo high
    omega
  have no (z : W) (m : z ∈ G.neighborFinset a) : bill G a z = load G a z := by
    have off : G.degree z ≠ 5 := fun d => any ⟨z,Finset.mem_filter.mpr ⟨m,d⟩⟩
    simp [bill,direct,off]
  have same : (∑ z ∈ G.neighborFinset a, bill G a z) =
      ∑ z ∈ G.neighborFinset a, load G a z := Finset.sum_congr rfl no
  have := quota geo h high
  omega

end Relay
end
end FourColor.Augment.Local.Straight.Surround
