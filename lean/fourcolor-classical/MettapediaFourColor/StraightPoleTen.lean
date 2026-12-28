import MettapediaFourColor.StraightPoleLoopColour

/-!
# Count every pentagon once without restricting triangles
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


def nearBare (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  (holes G).filter (G.Adj z)

/-- A pentagon touching a large vertex receives ten units at its own
site. Every other pentagon receives two units at each neighbour. -/
def required (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  (if G.degree z = 5 ∧ Touch G z then 10 else 0) + 2 * (nearBare G z).card

theorem required_total :
    ∑ z, required G z = 10 * (Fives G).card := by
  have edges : (∑ z, (nearBare G z).card) = (holes G).card * 5 := by
    have read (z : W) : (nearBare G z).card =
        ∑ p ∈ holes G, if G.Adj z p then 1 else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      rfl
    simp_rw [read]
    rw [Finset.sum_comm]
    have five (p : W) (m : p ∈ holes G) :
        (∑ z, if G.Adj z p then 1 else 0) = 5 := by
      have eq : Finset.univ.filter (fun z => G.Adj z p) = G.neighborFinset p := by
        ext z
        simp [adj_comm]
      rw [← Finset.sum_filter,eq,Finset.sum_const,smul_eq_mul,mul_one,
        card_neighborFinset_eq_degree,(mem_holes.mp m).1]
    rw [Finset.sum_congr rfl five,Finset.sum_const,smul_eq_mul]
  have yes : Finset.univ.filter (fun z => G.degree z = 5 ∧ Touch G z) =
      (Fives G).filter (Touch G) := by simp [Fives,Finset.filter_filter]
  unfold required
  rw [Finset.sum_add_distrib,← Finset.mul_sum,edges,← Finset.sum_filter,yes,
    Finset.sum_const,smul_eq_mul]
  have part := Finset.card_filter_add_card_filter_not (s := Fives G) (p := Touch G)
  unfold holes
  omega

theorem near_iff : p ∈ nearBare G z ↔ BareFive G p ∧ G.Adj z p := by
  rw [nearBare,Finset.mem_filter,mem_holes]

end
end FourColor.Augment.Local.Straight.Surround
