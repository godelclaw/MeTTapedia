import MettapediaFourColor.StraightAngleEuler

/-!
# An inherited condition on large vertices
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

def capacity (G : SimpleGraph W) (t : Finset W) :=
  ∑ v ∈ t, allowance (withinSet G t v)

/-- It is enough for all induced sets of large vertices to fall short
of Euler's demand. This is purely a condition on the original graph. -/
def Light (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ t ⊆ LargeFaces G, capacity G t < 480

theorem capacity_eq (G : SimpleGraph W) [G.LocallyFinite] :
    capacity G (LargeFaces G) = ∑ v ∈ LargeFaces G, allowance (largeDegree G v) := by
  simp only [capacity,all_sites]

omit [Fintype W] in
theorem max_capacity (G : SimpleGraph W) (t : Finset W) :
    capacity G t ≤ 40 * (t.card : ℤ) := by
  have b := Finset.sum_le_sum (s := t) fun v _ => allowance_max (withinSet G t v)
  simpa only [capacity,Finset.sum_const,nsmul_eq_mul,mul_comm] using b

theorem eleven (small : (LargeFaces G).card ≤ 11) : Light G := by
  intro t sub
  have := Finset.card_le_card sub
  have := max_capacity G t
  omega

/-- At twelve vertices, one vertex with three contacts
already lowers the allowance by at least five. Every proper subset
has at most eleven vertices. -/
theorem branch (size : (LargeFaces G).card ≤ 12)
    (many : 1 ≤ ((LargeFaces G).filter (fun v => 3 ≤ largeDegree G v)).card) : Light G := by
  intro t sub
  by_cases lt : t.card ≤ 11
  · have := max_capacity G t
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (show _ ≤ t.card by omega)
  rw [eq,capacity_eq]
  have b := Finset.sum_le_sum (s := LargeFaces G) (f := fun v =>
      allowance (largeDegree G v) + (if 3 ≤ largeDegree G v then (5 : ℤ) else 0))
    (g := fun _ => (40 : ℤ)) fun v _ => by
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


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
