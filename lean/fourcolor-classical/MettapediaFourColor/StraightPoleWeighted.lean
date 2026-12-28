import MettapediaFourColor.StraightPoleSettle

/-!
# The weighted sum over all large vertices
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

variable (h : Guards R)
include geo h

theorem weighted_vertex (v : W) :
    (if 7 ≤ G.degree v then valueAt G v else 0) + incoming G v ≤
      (if 7 ≤ G.degree v then 5 * (saved G v : ℤ) else 0) + outgoing G v + 4 * proceeds G v := by
  by_cases high : 7 ≤ G.degree v
  · have eq : incoming G v = 0 := Finset.sum_eq_zero fun _ m =>
      no_supplement geo ((G.mem_neighborFinset _ _).mp m).symm (by omega)
    simp only [high,↓reduceIte,eq,valueAt,funded high]
    omega
  have none : outgoing G v = 0 := by simp [outgoing,supplement,high]
  simpa only [high,↓reduceIte,none,zero_add] using refund_low geo h (y := v) (by omega)

theorem weighted_bound :
    ∑ a ∈ LargeFaces G, valueAt G a ≤ 5 * (∑ a ∈ LargeFaces G, saved G a : ℕ) := by
  have cost := Finset.sum_le_sum (s := Finset.univ) fun v _ => weighted_vertex geo h v
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,proceeds_zero,settle] at cost
  rw [← Finset.sum_filter,← Finset.sum_filter] at cost
  simp only [LargeFaces,Nat.cast_sum,Finset.mul_sum]
  simpa only [mul_zero,add_zero,add_le_add_iff_right] using cost

theorem weighted_ceiling :
    (∑ a ∈ LargeFaces G, valueAt G a) + 600 ≤ 300 * ((LargeFaces G).card : ℤ) := by
  have := save_budget geo h.cov h.balance
  have := weighted_bound geo h
  omega

theorem eight_or_more : 8 ≤ (LargeFaces G).card := by
  have k : (∑ _a ∈ LargeFaces G, (215 : ℤ)) ≤ ∑ a ∈ LargeFaces G, valueAt G a :=
    Finset.sum_le_sum fun _ m => value_large geo h (Finset.mem_filter.mp m).2
  rw [Finset.sum_const,nsmul_eq_mul] at k
  have := weighted_ceiling geo h
  omega

end
end FourColor.Augment.Local.Straight.Surround
