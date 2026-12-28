import MettapediaFourColor.StraightPoleDeletion

/-!
# Testing the large graph without listing subsets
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

theorem large_links (G : SimpleGraph W) [G.LocallyFinite] (v : W) :
    (links G (LargeFaces G) v).card = largeDegree G v := by
  apply congrArg Finset.card
  ext i
  simp [links,LargeFaces,and_comm]

omit [Fintype W] [G.LocallyFinite] in
theorem bill_card (s : Finset W) : bill G s ≤ 23 * s.card := by
  calc
    _ ≤ ∑ _v ∈ s, allowanceAt 0 :=
      Finset.sum_le_sum (fun v _ => allowance_anti (Nat.zero_le _))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]; rfl

theorem budget_six (few : (LargeFaces G).card ≤ 6)
    (small : rimCapacity G < 120) : WithinBudget G := by
  intro s sub
  by_cases short : s.card ≤ 5
  · have := bill_card (G := G) s
    omega
  rw [Finset.eq_of_subset_of_card_le sub (by omega),full_bill]
  exact small

/-- The test may ignore edges among the large vertices.
Use the degrees of the chosen spanning subgraph for the price test. -/
theorem budget_in_graph (A : SimpleGraph W) (sub : A ≤ G) (k : ℕ)
    (room : ∀ x ∈ LargeFaces G,
      6 * (links A (LargeFaces G) x).card ≤ allowanceAt (links A (LargeFaces G) x).card + k)
    (small : bill A (LargeFaces G) + k * ((LargeFaces G).card - 6) < 120) :
    WithinBudget G := by
  intro s inc
  by_cases few : s.card ≤ 5
  · have := bill_card (G := G) s
    omega
  have le : bill G s ≤ bill A s := by
    refine Finset.sum_le_sum (fun v _ => allowance_anti (Finset.card_le_card ?_))
    intro w h
    obtain ⟨m,e⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨m,sub e⟩
  apply lt_of_le_of_lt ((le.trans (bill_shrink inc room)).trans _) small
  exact Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.sub_le_sub_left (by omega) _)) _

theorem budget_by_price (k : ℕ)
    (room : ∀ x ∈ LargeFaces G, 6 * largeDegree G x ≤ allowanceAt (largeDegree G x) + k)
    (small : rimCapacity G + k * ((LargeFaces G).card - 6) < 120) :
    WithinBudget G := by
  apply budget_in_graph G le_rfl k
  · intro x hx
    rw [large_links]
    exact room x hx
  rwa [full_bill]

end
end FourColor.Augment.Local.Straight.Surround
