import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessRows

/-!
# Rank is additive exactly when restricting a row preserves the span
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I K : Type*} [Field K]
variable (M : Matrix W X K) (tag : X → I)

variable [Fintype I]

theorem part (i : I) : space (piece M tag i) ≤ LinearMap.range (join M tag) := by
  intro f hf
  let a := fun j => (⟨if j = i then f else 0,by
    split
    · subst j
      exact hf
    exact Submodule.zero_mem _⟩ : space (piece M tag j))
  refine ⟨a,?_⟩
  change (∑ j, if j = i then f else 0) = f
  simp

theorem closed :
    LinearMap.range (join M tag) ≤ space M ↔
      ∀ i w, (piece M tag i).row w ∈ space M := by
  constructor
  · intro h i w
    exact h (part M tag i (row_mem _ _))
  intro ok f hf
  obtain ⟨a,rfl⟩ := hf
  apply Submodule.sum_mem
  intro i _
  have sub : space (piece M tag i) ≤ space M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ok i w
  exact sub (a i).property

variable [Fintype X] [Finite W]

theorem rank_space : M.rank = Module.finrank K (space M) :=
  M.rank_eq_finrank_span_row

theorem rank_range : Module.finrank K (LinearMap.range (join M tag)) =
    ∑ i, (piece M tag i).rank := by
  rw [LinearMap.finrank_range_of_inj (injective M tag),Module.finrank_pi_fintype]
  exact sum_congr rfl fun _ _ => (rank_space _).symm

theorem rank_le : M.rank ≤ ∑ i, (piece M tag i).rank := by
  rw [← rank_range,rank_space]
  exact Submodule.finrank_mono (contained M tag)

theorem rank_iff :
    M.rank = ∑ i, (piece M tag i).rank ↔
      ∀ i w, (piece M tag i).row w ∈ space M := by
  rw [← closed,← rank_range,rank_space]
  refine ⟨fun h => (Submodule.eq_of_le_of_finrank_le (contained M tag) h.ge).ge,?_⟩
  exact fun h => le_antisymm (Submodule.finrank_mono (contained M tag))
    (Submodule.finrank_mono h)

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
