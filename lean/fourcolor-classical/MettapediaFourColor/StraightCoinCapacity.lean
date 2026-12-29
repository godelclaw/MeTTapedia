import MettapediaFourColor.StraightCoinEuler

/-!
# Capacity of the remaining vertices after an arbitrary deletion
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel Parallel Ternary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Pay
open Station
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {n : ℕ} [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}

/-- Count only contacts that survive when retaining t. -/
def withinSet (G : SimpleGraph W) (t : Finset W) (v : W) :=
  (t.filter (G.Adj v)).card

def capacity (G : SimpleGraph W) (t : Finset W) :=
  ∑ v ∈ t, allowance (withinSet G t v)

/-- It is enough for all induced sets of large vertices to fall short
of Euler's demand. This is purely a condition on the original graph. -/
def Light (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ t ⊆ LargeFaces G, capacity G t < 432

theorem all_sites (G : SimpleGraph W) [G.LocallyFinite] (v : W) :
    withinSet G (LargeFaces G) v = largeDegree G v := by
  apply congrArg Finset.card
  ext x
  simp [LargeFaces,and_comm]

theorem total (G : SimpleGraph W) [G.LocallyFinite] :
    capacity G (LargeFaces G) = ∑ v ∈ LargeFaces G, allowance (largeDegree G v) := by
  simp only [capacity,all_sites]

omit [Fintype W] in
theorem max_capacity (G : SimpleGraph W) (t : Finset W) :
    capacity G t ≤ 43 * (t.card : ℤ) := by
  have b := Finset.sum_le_sum (s := t) fun v _ => allowance_max (withinSet G t v)
  simpa only [capacity,Finset.sum_const,nsmul_eq_mul,mul_comm] using b

theorem ten (small : (LargeFaces G).card ≤ 10) : Light G := by
  intro t sub
  have := Finset.card_le_card sub
  have := max_capacity G t
  omega

/-- At eleven vertices, three vertices with at least three contacts
each already lower the allowance by at least 51. Every proper subset
has at most ten vertices. -/
theorem linked (size : (LargeFaces G).card ≤ 11)
    (many : 3 ≤ ((LargeFaces G).filter (fun v => 3 ≤ largeDegree G v)).card) : Light G := by
  intro t sub
  by_cases lt : t.card ≤ 10
  · have := max_capacity G t
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (show _ ≤ t.card by omega)
  rw [eq,total]
  have b := Finset.sum_le_sum (s := LargeFaces G) (f := fun v =>
      allowance (largeDegree G v) + (if 3 ≤ largeDegree G v then (17 : ℤ) else 0))
    (g := fun _ => (43 : ℤ)) fun v _ => by
      unfold allowance
      split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at b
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

end Pay
end
end FourColor.Augment.Local.Straight.Surround
