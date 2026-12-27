import Mettapedia.Combinatorics.WitnessRigidity.CirculationRoundingBalanced
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# Counting the neighbours of a Boolean point

Insert a missing element to move forward one rank. From the top go
back to the empty set. All sets at a given rank have the same counts
of predecessors and successors.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
open Finset CirculationRounding
open scoped Classical

variable {m g r : ℕ}

abbrev Cube (m : ℕ) := Finset (Fin m)

def Up (x y : Cube m) := x ⊆ y ∧ y.card = x.card + 1

theorem up_iff {x y : Cube m} :
    Up x y ↔ ∃ i ∉ x, insert i x = y := by
  constructor
  · rintro ⟨le, size⟩
    have ne : ¬ y ⊆ x := fun sub => by have := card_le_card sub; omega
    obtain ⟨i, hi, out⟩ := Finset.not_subset.mp ne
    exact ⟨i, out, eq_of_subset_of_card_le (insert_subset hi le)
      (by rw [card_insert_of_notMem out, size])⟩
  rintro ⟨i, hi, rfl⟩
  exact ⟨subset_insert _ _, card_insert_of_notMem hi⟩

theorem down_iff {x y : Cube m} :
    Up x y ↔ ∃ i ∈ y, y.erase i = x := by
  rw [up_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, mem_insert_self _ _, erase_insert hi⟩
  rintro ⟨i, hi, rfl⟩
  exact ⟨i, notMem_erase _ _, insert_erase hi⟩

theorem out_count (x : Cube m) :
    (univ.filter (Up x)).card = m - x.card := by
  have eq : univ.filter (Up x) = (univ \ x).image (fun i => insert i x) := by
    ext y
    simp [up_iff]
  have inj : Set.InjOn (fun i => insert i x) (↑(univ \ x : Cube m)) := by
    intro i hi j _ e
    dsimp only at e
    have mem : i ∈ insert j x := e ▸ mem_insert_self _ _
    exact (mem_insert.mp mem).resolve_right (mem_sdiff.mp hi).2
  rw [eq, card_image_of_injOn inj, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin]

theorem in_count (y : Cube m) :
    (univ.filter (fun x => Up x y)).card = y.card := by
  have eq : univ.filter (fun x => Up x y) = y.image (fun i => y.erase i) := by
    ext x
    simp [down_iff]
  have inj : Set.InjOn (fun i => y.erase i) (↑y) := by
    intro i hi j _ e
    dsimp only at e
    by_contra ne
    exact notMem_erase i y (e.symm ▸ (mem_erase.mpr ⟨ne, hi⟩ : i ∈ y.erase j))
  rw [eq, card_image_of_injOn inj]

theorem rank_bound (x : Cube m) : x.card ≤ m := by simpa using card_le_univ x

theorem top_iff (x : Cube m) : x = univ ↔ x.card = m := by
  rw [← card_eq_iff_eq_univ, Fintype.card_fin]

end Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
