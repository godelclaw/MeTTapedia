import MettapediaFourColor.StraightPoleTallSlots

/-!
# Only a seven or an exposed pentagon can pay the deficit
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

variable {c d u : W}


/-- Discount contacts already repaired by the single-pentagon law. -/
def exposedFives (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter fun p => ∃ a, G.Adj p a ∧ 7 ≤ G.degree a ∧
    (8 ≤ G.degree a ∨ Touch G a)

include geo in
theorem pressure (cov : Covered G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    16 + tallExtras G ≤ (LargeFaces G).card + highFives G := by
  have b := four_demand geo cov
  change 4 * (Fives G).card ≤ hexEdges G + 4 * highFives G at b
  have := tall_slots G
  have := hex_high_disjoint G
  omega

theorem discounted (avoid : ∀ a, G.degree a = 7 → ¬Touch G a →
    ∀ p, G.Adj a p → G.degree p ≠ 5) : highFives G ≤ (exposedFives G).card := by
  apply Finset.card_le_card
  intro p h
  obtain ⟨m,a,e,d⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨m,a,e,d,?_⟩
  by_cases big : 8 ≤ G.degree a
  · exact .inl big
  refine .inr ?_
  by_contra t
  exact avoid _ (by omega) t p e.symm (Finset.mem_filter.mp m).2

include geo in
theorem sixteen (cov : Covered G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (avoid : ∀ a, G.degree a = 7 → ¬Touch G a →
      ∀ p, G.Adj a p → G.degree p ≠ 5) :
    16 ≤ sevenCount G + (exposedFives G).card := by
  have := pressure geo cov euler
  have := discounted avoid
  have := tall_sevens G
  omega

end
end FourColor.Augment.Local.Straight.Surround
