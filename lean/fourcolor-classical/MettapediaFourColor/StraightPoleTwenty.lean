import MettapediaFourColor.StraightPoleLossBudget

/-!
# Exact equality forces a unique large neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}


omit [Finite W] in
theorem not_five_loss (h : G.degree z ≠ 5) : 6 ≤ loss G z := by
  unfold loss slot
  split_ifs <;> omega

omit [Finite W] in
theorem few_pentagons_loss :
    6 * G.degree v ≤ losses G v + 6 * (rim_fives G v).card := by
  have b := Finset.sum_le_sum (s := G.neighborFinset v) (f := fun _ => 6)
    (g := fun z => loss G z + if G.degree z = 5 then 6 else 0) (by
      intro z _
      split
      · omega
      next h => have := not_five_loss h; omega)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    card_neighborFinset_eq_degree,smul_eq_mul,smul_eq_mul] at b
  unfold losses rim_fives
  omega

/-- Only isolated vertices of degree at least eight with at most
three non-pentagonal neighbours can evade the local estimate. -/
def Rich (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  8 ≤ G.degree v ∧ ¬Touch G v ∧ G.degree v < (rim_fives G v).card + 4

include geo in
theorem twenty_or_rich (bad : ∀ x, ¬FitsRim R x) (high : 7 ≤ G.degree v)
    (plain : ¬Rich G v) :
    20 ≤ losses G v ∧ (losses G v ≤ 20 → ∃! b, G.Adj v b ∧ 7 ≤ G.degree b) := by
  by_cases hot : Touch G v
  · obtain ⟨b,vb,hb⟩ := hot
    obtain ⟨l,u⟩ := edge_loss geo high vb hb
    exact ⟨l,fun h => ⟨b,⟨vb,hb⟩,fun x k => u h x k.1 k.2⟩⟩
  have bound := few_pentagons_loss (G := G) (v := v)
  have room : (rim_fives G v).card + 4 ≤ G.degree v := by
    by_cases seven : G.degree v = 7
    · rw [isolated_empty bad seven hot,Finset.card_empty]
      omega
    exact le_of_not_gt fun t => plain ⟨by omega,hot,t⟩
  exact ⟨by omega,fun _ => by omega⟩

end
end FourColor.Augment.Local.Straight.Surround
