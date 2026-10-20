import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# A defect budget supplies a complete degree-six star

If no degree-six vertex has only degree-six neighbours, the closed
neighbourhoods of the actual non-six vertices cover the whole graph.
Their total degree-plus-one budget bounds its number of vertices. No
embedding, connectedness, colouring or configuration data are needed.
-/

namespace FourColor.SixStarCounting

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]

def defects : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.degree v ≠ 6

def AllSixStar : Prop :=
  ∃ v, G.degree v = 6 ∧ ∀ w, G.Adj v w → G.degree w = 6

omit [DecidableRel G.Adj] in
/-- A missing six-star forces every vertex into a defect's actual closed
neighbourhood. -/
theorem cover (missing : ¬ AllSixStar G) :
    (Finset.univ : Finset V) ⊆
      (defects G).biUnion (fun v => insert v (G.neighborFinset v)) := by
  classical
  intro v _
  by_cases bad : G.degree v ≠ 6
  · exact Finset.mem_biUnion.mpr ⟨v, by simp [defects, bad], by simp⟩
  · have six : G.degree v = 6 := not_ne_iff.mp bad
    obtain ⟨w, adjacent, defect⟩ : ∃ w, G.Adj v w ∧ G.degree w ≠ 6 := by
      by_contra! all
      exact missing ⟨v, six, all⟩
    exact Finset.mem_biUnion.mpr
      ⟨w, by simp [defects, defect], Finset.mem_insert_of_mem (by
        exact (G.mem_neighborFinset _ _).mpr adjacent.symm)⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_le_defect_budget (missing : ¬ AllSixStar G) :
    Fintype.card V ≤ ∑ v ∈ defects G, (G.degree v + 1) := by
  classical
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ ((defects G).biUnion (fun v => insert v (G.neighborFinset v))).card :=
      Finset.card_le_card (cover G missing)
    _ ≤ ∑ v ∈ defects G, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The strict degree budget supplies an actual vertex and its complete
six-neighbour condition, rather than a favourable colouring. -/
theorem exists_of_budget_lt
    (large : (∑ v ∈ defects G, (G.degree v + 1)) < Fintype.card V) :
    AllSixStar G := by
  classical
  by_contra missing
  exact (not_lt_of_ge (card_le_defect_budget G missing)) large

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- With degrees five or six, the defect budget is exactly six times the
number of degree-five vertices. -/
theorem budget_of_five_six (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    (∑ v ∈ defects G, (G.degree v + 1)) = 6 * (defects G).card := by
  classical
  calc
    _ = ∑ _v ∈ defects G, 6 := by
      apply Finset.sum_congr rfl
      intro v hv
      have bad : G.degree v ≠ 6 := (Finset.mem_filter.mp hv).2
      rw [(degrees v).resolve_right bad]
    _ = _ := by simp [Nat.mul_comm]

end
end FourColor.SixStarCounting
