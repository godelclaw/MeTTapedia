import Mettapedia.Combinatorics.WitnessRigidity.CirculationRoundingSlots
import Mathlib.Combinatorics.Hall.Basic

/-!
# A permutation inside a nonnegative transport of unit masses

This is the support step in the Birkhoff theorem. Hall's condition
follows by counting the total mass exported by each set of rows.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
open Finset
open scoped Classical

variable {X Y : Type*} {m g : ℕ}

variable [Fintype X]

theorem supported (a : X → X → ℚ) (pos : ∀ i j, 0 ≤ a i j)
    (outgoing : ∀ i, ∑ j, a i j = 1) (incoming : ∀ j, ∑ i, a i j = 1) :
    ∃ σ : Equiv.Perm X, ∀ i, 0 < a i (σ i) := by
  let N (i : X) := univ.filter (fun j => 0 < a i j)
  have hall (s : Finset X) : s.card ≤ (s.biUnion N).card := by
    let T := s.biUnion N
    have eq (i) (hi : i ∈ s) : ∑ j ∈ T, a i j = 1 := by
      rw [← outgoing i]
      apply sum_subset (subset_univ _)
      intro j _ outside
      exact le_antisymm (le_of_not_gt fun h =>
        outside (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)) (pos i j)
    have bound (j) : ∑ i ∈ s, a i j ≤ 1 := by
      rw [← incoming j]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i j)
    have cast : (s.card : ℚ) ≤ T.card := by
      calc
        _ = ∑ _ ∈ s, (1 : ℚ) := by simp
        _ = ∑ i ∈ s, ∑ j ∈ T, a i j := sum_congr rfl fun i hi => (eq i hi).symm
        _ = ∑ j ∈ T, ∑ i ∈ s, a i j := sum_comm
        _ ≤ ∑ _ ∈ T, (1 : ℚ) := sum_le_sum fun j _ => bound j
        _ = _ := by simp
    exact Nat.cast_le.mp cast
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i => (mem_filter.mp (mem i)).2⟩

end Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
