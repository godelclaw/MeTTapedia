import MettapediaFourColor.StraightPoleOctagon

/-!
# Overlapping rims and the Euler deficit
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

/-- A large vertex may contribute only if it touches another large
vertex or has at least nine neighbours. Count in sixths. -/
def excess (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℕ :=
  if G.degree a ≤ 8 ∧ ¬Touch G a then 0 else
    2 * ((G.degree a - (singles G a).card) / 2) +
      3 * ((rim_fives G a).card + (singles G a).card) + 36 - 6 * G.degree a

def exposed (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℕ :=
  if G.degree a ≤ 8 ∧ ¬Touch G a then 0 else
    min 6 ((rim_fives G a).card + 7 - G.degree a)

omit [Fintype W] in
theorem inc_bounds (a : W) :
    (singles G a).card ≤ (rim_fives G a).card ∧ (rim_fives G a).card ≤ G.degree a := by
  constructor
  · apply Finset.card_le_card
    intro w m
    obtain ⟨adj,d,_⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨adj,d⟩
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

theorem ceiling {d f u : ℕ} (size : f ≤ d) (sub : u ≤ f) :
    2 * ((d-u) / 2) + 3 * (f+u) + 36 - 6 * d ≤ 6 * min 6 (f+7-d) := by
  by_cases eq : u = f <;> omega

omit [Fintype W] in
theorem excess_le (a : W) : excess G a ≤ 6 * exposed G a := by
  unfold excess exposed
  split
  · simp
  exact ceiling (inc_bounds (G := G) a).2 (inc_bounds a).1

variable (h : LastRules R)
include geo h

theorem payment (high : 7 ≤ G.degree a) :
    units G a + 36 ≤ 6 * G.degree a + excess G a := by
  have room := packed geo h high
  have sub := (inc_bounds (G := G) a).1
  unfold units excess
  split
  · rename_i small
    have := sparse_small geo h high small.1 small.2
    have bound := ceiling (inc_bounds (G := G) a).2 sub
    omega
  omega

theorem seventy_two : 72 ≤ ∑ a ∈ LargeFaces G, excess G a := by
  have total := unit_demand geo h
  have cost := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    payment geo h (a := a) (Finset.mem_filter.mp m).2
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    ← Finset.mul_sum,← places] at cost
  have := h.balance
  omega

theorem twelve : 12 ≤ ∑ a ∈ LargeFaces G, exposed G a := by
  have cmp := Finset.sum_le_sum (s := LargeFaces G) fun a _ => excess_le (G := G) a
  rw [← Finset.mul_sum] at cmp
  have := seventy_two geo h
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
