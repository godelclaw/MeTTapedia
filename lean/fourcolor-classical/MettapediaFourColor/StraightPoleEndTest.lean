import MettapediaFourColor.StraightPoleSpareEnds

/-!
# Counting the exceptions to the end argument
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

def riskAt (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  G.degree a < 18 ∧ (Touch G a ∨ (9 ≤ G.degree a ∧ ∃ t, G.Adj a t ∧ contested G a t))

def roughRims (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter (riskAt G)

def endTest (G : SimpleGraph W) [G.LocallyFinite] :=
  11 * (roughRims G).card + 3 * (longBranches G).card < 36

theorem limit_sum :
    (∑ a ∈ LargeFaces G, endLimit G a) ≤ 6 * (Directions G).card + 22 * (roughRims G).card := by
  have cmp (a) (m : a ∈ LargeFaces G) :
      endLimit G a ≤ 6 * G.degree a + if riskAt G a then 22 else 0 := by
    have high : 7 ≤ G.degree a := (Finset.mem_filter.mp m).2
    unfold endLimit
    split
    · omega
    rename_i risk
    by_cases tall : 18 ≤ G.degree a
    · omega
    have hit : riskAt G a := by
      refine ⟨by omega,?_⟩
      by_cases touch : Touch G a
      · exact .inl touch
      right
      constructor
      · by_contra! lower
        exact risk (.inl ⟨by omega,touch⟩)
      by_contra no
      exact risk (.inr ⟨touch,fun t e bad => no ⟨t,e,bad⟩⟩)
    rw [ite_eq_left hit]
    omega
  have sum := Finset.sum_le_sum cmp
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,
    ← Finset.mul_sum,← degree_sum,mul_comm _ 22] at sum
  exact sum

include geo in
theorem test_budget (h : LastRules R) (small : endTest G) : endBudget G := by
  have := limit_sum (G := G)
  have := middle_count geo h
  unfold endTest at small
  unfold endBudget
  omega

theorem eleven (clear : ∀ a, 7 ≤ G.degree a → ¬riskAt G a)
    (few : (longBranches G).card ≤ 11) : endTest G := by
  have off : roughRims G = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a m
    obtain ⟨s,v⟩ := Finset.mem_filter.mp m
    exact clear a (Finset.mem_filter.mp s).2 v
  unfold endTest
  rw [off,Finset.card_empty]
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
