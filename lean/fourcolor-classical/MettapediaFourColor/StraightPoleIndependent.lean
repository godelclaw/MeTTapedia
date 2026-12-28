import MettapediaFourColor.StraightPolePacking

/-!
# The sparse vertices have three pairwise nonadjacent representatives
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

def TwoIndependent (G : SimpleGraph W) (s : Finset W) :=
  ∀ t ⊆ s, Separate G t → t.card ≤ 2

omit [Fintype W] [G.LocallyFinite] in
theorem bill_packed {s : Finset W} (small : TwoIndependent G s) : bill G s ≤ 102 := by
  obtain ⟨t,sub,free,h⟩ := pack G s
  exact h.trans (Nat.mul_le_mul_left 51 (small t sub free))

theorem independent_budget (small : TwoIndependent G (LargeFaces G)) : WithinBudget G := by
  intro s sub
  exact lt_of_le_of_lt (bill_packed (G := G) (s := s)
    (fun t m => small t (m.trans sub))) (by decide)

theorem sparse_bill (G : SimpleGraph W) [G.LocallyFinite] :
    rimCapacity G ≤ bill G (sparseLarge G) := by
  have sub : sparseLarge G ⊆ LargeFaces G := Finset.filter_subset _ _
  calc
    _ = ∑ v ∈ sparseLarge G, allowanceAt (largeDegree G v) := by
      symm
      refine Finset.sum_subset sub fun v mem out => ?_
      have high : ¬ largeDegree G v ≤ 4 := fun le => out (Finset.mem_filter.mpr ⟨mem,le⟩)
      unfold allowanceAt quota
      split_ifs <;> omega
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      apply allowance_anti
      apply Finset.card_le_card
      intro w hw
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,
        (Finset.mem_filter.mp (sub m)).2⟩

theorem sparse_packing (big : 120 ≤ rimCapacity G) :
    ∃ t ⊆ sparseLarge G, Separate G t ∧ 3 ≤ t.card := by
  obtain ⟨t,sub,free,bound⟩ := pack G (sparseLarge G)
  have := sparse_bill G
  exact ⟨t,sub,free,by omega⟩

end
end FourColor.Augment.Local.Straight.Surround
