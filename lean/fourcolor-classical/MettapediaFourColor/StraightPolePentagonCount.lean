import MettapediaFourColor.StraightPolePentagonLeaf

/-!
# Every induced pentagon cluster has a degree bound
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

open scoped Classical

variable (s : Finset W)

def inFive (G : SimpleGraph W) (s : Finset W) (x : W) :=
  s.filter (fun y => G.Adj x y)

omit [Fintype W] in
theorem inFive_subset (five : ∀ p ∈ s, G.degree p = 5) :
    inFive G s x ⊆ atFives G x := by
  intro y m
  obtain ⟨ys,xy⟩ := Finset.mem_filter.mp m
  exact mem_atFives.mpr ⟨xy, five y ys⟩

omit [Fintype W] in
theorem inFive_branch (h : Pruned G) (five : ∀ p ∈ s, G.degree p = 5)
    (xs : x ∈ s) (many : 3 ≤ (inFive G s x).card) :
    (inFive G s x).card = 3 ∧ (SeesEight G x ∨
      ∃ y ∈ s, atFives G y = {x}) := by
  have sub : inFive G s x ⊆ atFives G x := inFive_subset s five
  have size := Finset.card_le_card sub
  obtain ⟨num,high|⟨y,mem,leaf⟩⟩ := h x (five x xs) (many.trans size)
  · exact ⟨by omega, .inl high⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [← eq] at mem
  exact ⟨by omega, .inr ⟨y, (Finset.mem_filter.mp mem).1, leaf⟩⟩

omit [Fintype W] in
theorem inFive_branches (h : Pruned G) (five : ∀ p ∈ s, G.degree p = 5) :
    (s.filter fun x => 3 ≤ (inFive G s x).card ∧ ¬ SeesEight G x).card ≤
      (s.filter fun y => (inFive G s y).card ≤ 1).card := by
  let f (x : W) := if ok : ∃ y ∈ s, atFives G y = {x} then Classical.choose ok else x
  have hit {x} (xs : x ∈ s) (hx : 3 ≤ (inFive G s x).card ∧ ¬ SeesEight G x) :
      f x ∈ s ∧ atFives G (f x) = {x} := by
    have ok := (inFive_branch s h five xs hx.1).2.resolve_left hx.2
    simpa only [f, ok, ↓reduceDIte] using Classical.choose_spec ok
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    obtain ⟨xs,hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨mem,leaf⟩ := hit xs hx
    have bd : (inFive G s (f x)).card ≤ (atFives G (f x)).card :=
      Finset.card_le_card (inFive_subset s five)
    rw [leaf, Finset.card_singleton] at bd
    exact Finset.mem_filter.mpr ⟨mem, bd⟩
  intro x hx y hy same
  obtain ⟨xs,hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨ys,hy⟩ := Finset.mem_filter.mp hy
  have eq := (hit xs hx).2
  rw [same, (hit ys hy).2] at eq
  simpa using eq.symm

end
end FourColor.Augment.Local.Straight.Surround
