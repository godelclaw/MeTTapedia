import MettapediaFourColor.StraightPoleLower

/-!
# Double counting two-step incidences with bare pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable [Fintype W]

include geo in
theorem bare_budget (cov : Covered G) (free : NoTriangle G) :
    4 * (holes G).card ≤ ∑ v ∈ LargeFaces G, 2 * G.degree v / 3 := by
  have a := Finset.sum_le_sum (s := holes G) fun p m =>
    lower_incidence geo cov free (mem_holes.mp m)
  have b : (∑ v ∈ LargeFaces G, ((holes G).filter (fun p => Via G p v)).card) ≤
      ∑ v ∈ LargeFaces G, 2 * G.degree v / 3 := by
    apply Finset.sum_le_sum
    intro v m
    have := upper_incidence geo cov free (Finset.mem_filter.mp m).2
    omega
  have count (s : Finset W) (f : W → Prop) [DecidablePred f] :
      (s.filter f).card = ∑ x ∈ s, if f x then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at a
  refine a.trans (le_trans ?_ b)
  simp only [count]
  rw [Finset.sum_comm]

/-- Every pentagon has a direct large contact or is counted as a hole. -/
theorem rim_or_hole :
    (Fives G).card ≤ (holes G).card + ∑ v ∈ LargeFaces G, (rim_fives G v).card := by
  classical
  have sub : Fives G ⊆ holes G ∪ (LargeFaces G).biUnion (rim_fives G) := by
    intro x m
    by_cases h : Touch G x
    · obtain ⟨v,e,a⟩ := h
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,
            (Finset.mem_filter.mp m).2⟩⟩))
    exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨m,h⟩))
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))

end
end FourColor.Augment.Local.Straight.Surround
