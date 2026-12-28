import MettapediaFourColor.StraightPoleAdjustedMap

/-!
# Four different sites must retain an excess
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

/-- Candidates for positive cost. All conditions concern the original graph. -/
def difficult (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  G.degree a < (rim_fives G a).card + 7 ∧ G.degree a < 12 + (hinges G a).card ∧
  G.degree a + 2 * (largeRim G a).card < 18 ∧
  (Touch G a ∨ (9 ≤ G.degree a ∧ (runFour G a ∨ ∃ t, G.Adj a t ∧ contested G a t)))

def candidates (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter (difficult G)

omit [Fintype W] in
theorem local_spare (ok : ¬difficult G a) :
    adjusted G a ≤ 6 * G.degree a := by
  unfold adjusted
  split
  · exact min_le_left _ _
  rename_i off
  apply supported_le
  by_contra v
  unfold supported at v
  push Not at v
  refine ok ⟨v.2.2.1,v.2.2.2.1,v.2.2.2.2,?_⟩
  by_cases touch : Touch G a
  · exact .inl touch
  have tall : 9 ≤ G.degree a := by
    by_contra small
    exact touch (v.2.1 (by omega))
  refine .inr ⟨tall,?_⟩
  by_contra! p
  exact off ⟨tall,touch,p.1,p.2⟩

omit [Fintype W] in
theorem local_max (high : 7 ≤ G.degree a) : adjusted G a ≤ 6 * G.degree a + 18 := by
  have cost : adjusted G a ≤ allowance G a := by
    unfold adjusted
    split
    · exact min_le_right _ _
    exact le_rfl
  by_cases tall : 9 ≤ G.degree a
  · unfold allowance at cost
    omega
  by_cases large : Touch G a
  · obtain ⟨b,e,hb⟩ := large
    have pos : 0 < (largeRim G a).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hb⟩⟩
    unfold allowance at cost
    omega
  have small : supported G a := .inr (.inl ⟨by omega,large⟩)
  have := supported_le small
  omega

theorem three_sites (few : (candidates G).card ≤ 3) : enough G := by
  have pay := Finset.sum_le_sum (s := LargeFaces G)
    (f := adjusted G) (g := fun a => 6 * G.degree a + if difficult G a then 18 else 0)
    (by
      intro a m
      have high := (Finset.mem_filter.mp m).2
      split
      · exact local_max high
      rw [add_zero]
      exact local_spare (by assumption))
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,
    ← Finset.mul_sum,← degree_sum] at pay
  unfold enough
  change ((LargeFaces G).filter fun a => difficult G a).card ≤ 3 at few
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
