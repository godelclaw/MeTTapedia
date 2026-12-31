import MettapediaFourColor.StraightRebateEuler

/-!
# Passing the capacity restriction to every smaller graph
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

open View

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

def capacity (G : SimpleGraph W) (t : Finset W) :=
  ∑ v ∈ t, allowance (withinSet G t v)

/-- It is enough for all induced sets of large vertices to fall short
of Euler's demand. This is purely a condition on the original graph. -/
def Light (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ t ⊆ LargeFaces G, capacity G t < 46080

theorem capacity_eq (G : SimpleGraph W) [G.LocallyFinite] :
    capacity G (LargeFaces G) = ∑ v ∈ LargeFaces G, allowance (largeDegree G v) := by
  simp only [capacity,all_sites]

omit [Fintype W] in
theorem max_capacity (G : SimpleGraph W) (t : Finset W) :
    capacity G t ≤ 3288 * (t.card : ℤ) := by
  have b := Finset.sum_le_sum (s := t) fun v _ => allowance_max (withinSet G t v)
  simpa only [capacity,Finset.sum_const,nsmul_eq_mul,mul_comm] using b

theorem fourteen (small : (LargeFaces G).card ≤ 14) : Light G := by
  intro t sub
  have := Finset.card_le_card sub
  have := max_capacity G t
  omega

theorem at_fifteen (size : (LargeFaces G).card ≤ 15)
    (bound : capacity G (LargeFaces G) < 46080) : Light G := by
  intro t sub
  by_cases small : t.card ≤ 14
  · have := max_capacity G t
    omega
  rw [Finset.eq_of_subset_of_card_le sub (show _ ≤ t.card by omega)]
  exact bound

omit [Fintype W] [G.LocallyFinite] in
theorem single_drop (t : Finset W) (hv : v ∈ t) :
    capacity G t ≤ 3288 * ((t.card : ℤ) - 1) + allowance (withinSet G t v) := by
  have b := Finset.sum_le_sum (s := t.erase v) fun u _ => allowance_max (withinSet G t u)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hv,Nat.cast_sub
    (Finset.card_pos.mpr ⟨v,hv⟩), Nat.cast_one] at b
  rw [capacity,← Finset.sum_erase_add _ _ hv,mul_comm]
  exact add_le_add_left b _

theorem six_in_fifteen (size : (LargeFaces G).card ≤ 15)
    (hv : v ∈ LargeFaces G) (many : 6 ≤ largeDegree G v) : Light G := by
  apply at_fifteen size
  have b := single_drop (G := G) _ hv
  rw [all_sites] at b
  unfold allowance at b
  omega

omit [Fintype W] [G.LocallyFinite] in
theorem inherited {V : Type} {K : SimpleGraph V} (j : V ↪ W) (t : Finset V)
    (edges : ∀ a ∈ t, ∀ b ∈ t, G.Adj (j a) (j b) → K.Adj a b) :
    capacity K t ≤ capacity G (t.map j) := by
  rw [capacity,capacity,Finset.sum_map]
  apply Finset.sum_le_sum
  intro a ha
  apply allowance_anti
  unfold withinSet
  rw [← Finset.card_map (f := j) (s := t.filter (K.Adj a))]
  apply Finset.card_le_card
  intro x mem
  obtain ⟨hit,adj⟩ := Finset.mem_filter.mp mem
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hit
  exact Finset.mem_map.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,edges a ha b hb adj⟩,rfl⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
