import MettapediaFourColor.StraightPoleHexAccount

/-!
# A geometric lower bound without a separation hypothesis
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


include geo in
theorem four_per_hole (cov : Covered G) :
    4 * (holes G).card ≤ ∑ a ∈ LargeFaces G, (hexRim G a).card := by
  have lower := Finset.sum_le_sum (s := holes G) fun p m =>
    pentagon_share geo cov (mem_holes.mp m)
  have read (p : W) : (∑ z ∈ G.neighborFinset p, halfShare G z) =
      ∑ z, if G.Adj z p then halfShare G z else 0 := by
    have eq : Finset.univ.filter (fun z => G.Adj z p) = G.neighborFinset p := by
      ext z
      simp [adj_comm]
    rw [← Finset.sum_filter,eq]
  have read' (z : W) : (∑ p ∈ holes G, if G.Adj z p then halfShare G z else 0) =
      (nearBare G z).card * halfShare G z := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    rfl
  simp_rw [read] at lower
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_comm] at lower
  simp_rw [read'] at lower
  have upper := Finset.sum_le_sum (s := Finset.univ) fun z _ => covered_shares geo cov z
  rw [hex_account] at upper
  omega

/-- Count actual large to six edges. Repeated incidences with the same
hexagon matter when that hexagon is alone between two pairs. -/
def hexEdges (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, (hexRim G a).card

omit [Fintype W] in
theorem hex_le (a : W) : (hexRim G a).card ≤ G.degree a :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_neighborFinset_eq_degree G a)

include geo in
theorem four_demand (cov : Covered G) :
    4 * (Fives G).card ≤ hexEdges G + 4 * ((Fives G).filter (Touch G)).card := by
  have price := four_per_hole geo cov
  have part := Finset.card_filter_add_card_filter_not (s := Fives G) (p := Touch G)
  unfold holes at price
  unfold hexEdges
  omega

end
end FourColor.Augment.Local.Straight.Surround
