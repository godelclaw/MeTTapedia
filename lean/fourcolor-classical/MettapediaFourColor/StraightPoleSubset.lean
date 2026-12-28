import MettapediaFourColor.StraightPoleCapacity

/-!
# A budget that is inherited by every surviving subset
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

/-- Number of neighbours still present in the specified set. -/
def links (G : SimpleGraph W) (s : Finset W) (v : W) :=
  s.filter (fun y => G.Adj v y)

def bill (G : SimpleGraph W) (s : Finset W) :=
  ∑ v ∈ s, allowanceAt (links G s v).card

/-- Only deletion of large vertices can increase the individual allowance
of a surviving vertex. Test every subset using its own internal degrees. -/
def WithinBudget (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ s ⊆ LargeFaces G, bill G s < 120

theorem allowance_anti {m n : ℕ} (h : m ≤ n) : allowanceAt n ≤ allowanceAt m := by
  unfold allowanceAt quota
  split_ifs <;> omega

omit [Fintype W] [G.LocallyFinite] in
theorem bill_image {U : Type} (A : SimpleGraph U) (s : Finset W) (j : W ↪ U)
    (keep : ∀ x ∈ s, ∀ y ∈ s, A.Adj (j x) (j y) → G.Adj x y) :
    bill G s ≤ bill A (s.map j) := by
  unfold bill
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro x hx
  apply allowance_anti
  rw [← Finset.card_map (f := j) (s := links G s x)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨mem,edge⟩ := Finset.mem_filter.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
  exact Finset.mem_map.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,keep x hx y hy edge⟩,rfl⟩

theorem full_bill (G : SimpleGraph W) [G.LocallyFinite] : bill G (LargeFaces G) = rimCapacity G := by
  unfold bill rimCapacity
  refine Finset.sum_congr rfl fun v _ => ?_
  have eq : links G (LargeFaces G) v = (G.neighborFinset v).filter (fun z => 7 ≤ G.degree z) := by
    ext x
    simp [links,LargeFaces,and_comm]
  rw [eq,largeDegree]

theorem WithinBudget.strict (h : WithinBudget G) : rimCapacity G < 120 := by
  rw [← full_bill]
  exact h _ (Finset.Subset.refl _)

end
end FourColor.Augment.Local.Straight.Surround
