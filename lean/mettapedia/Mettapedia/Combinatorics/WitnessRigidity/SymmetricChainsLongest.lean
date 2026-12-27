import Mettapedia.Combinatorics.WitnessRigidity.SymmetricChainsDecomposition
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Choosing the longest chains

Order the chains by their lower endpoints. Every rank meets an initial
segment of this order. Keeping g longest chains thus hits as many members
as possible on every rank simultaneously.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
open Finset
open scoped Classical

variable {W I : Type*} {S : Finset W} {f : Finset W → I} {lo : I → ℕ}

/-- Select a prescribed number of labels in increasing order of cost. -/
theorem cheapest (U : Finset I) (lo : I → ℕ) {g : ℕ} (le : g ≤ U.card) :
    ∃ T ⊆ U, T.card = g ∧ ∀ i ∈ T, ∀ j ∈ U, j ∉ T → lo i ≤ lo j := by
  induction g with
  | zero => exact ⟨∅, empty_subset _, rfl, fun _ mem => (notMem_empty _ mem).elim⟩
  | succ g ih =>
    obtain ⟨T, sub, size, low⟩ := ih (by omega)
    have ne : (U \ T).Nonempty :=
      card_pos.mp (by rw [card_sdiff_of_subset sub]; omega)
    obtain ⟨x, hx, best⟩ := exists_min_image _ lo ne
    obtain ⟨ux, tx⟩ := mem_sdiff.mp hx
    refine ⟨insert x T, insert_subset ux sub, by rw [card_insert_of_notMem tx, size],
      fun i hi j hj out => ?_⟩
    have tj : j ∉ T := fun mem => out (mem_insert_of_mem mem)
    rcases mem_insert.mp hi with rfl | m
    · exact best _ (mem_sdiff.mpr ⟨hj, tj⟩)
    exact low i m j hj tj

/-- Labels meeting a given rank are an initial segment. -/
theorem Symmetric.initial (h : Symmetric S f lo) {i j : I} {r : ℕ}
    (hj : j ∈ (powersetCard r S).image f) (le : lo i ≤ lo j) :
    i ∈ (powersetCard r S).image f := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
  obtain ⟨sx, cx⟩ := mem_powersetCard.mp hx
  have b := h.bounds sx
  obtain ⟨y, sy, fy, cy⟩ := (h.range i r).mpr (by omega)
  exact mem_image.mpr ⟨y, mem_powersetCard.mpr ⟨sy, cy⟩, fy⟩

theorem Symmetric.rank_inj (h : Symmetric S f lo) (r : ℕ) :
    Set.InjOn f (powersetCard r S : Set (Finset W)) := by
  intro x hx y hy eq
  obtain ⟨sx, cx⟩ := mem_powersetCard.mp hx
  obtain ⟨sy, cy⟩ := mem_powersetCard.mp hy
  exact eq_of_subset_of_card_le (h.chain sx sy eq (by omega)) (by omega)

theorem Symmetric.rank_card [Fintype I] (h : Symmetric S f lo)
    {T : Finset I} (low : ∀ i ∈ T, ∀ j ∈ (univ : Finset I), j ∉ T → lo i ≤ lo j)
    (r : ℕ) :
    ((powersetCard r S).filter fun x => f x ∈ T).card = min T.card (S.card.choose r) := by
  let A := powersetCard r S
  have eq : (A.filter fun x => f x ∈ T).image f = T ∩ A.image f := by
    ext i
    simp only [mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨x, ⟨hx, inT⟩, rfl⟩
      exact ⟨inT, x, hx, rfl⟩
    rintro ⟨hi, x, hx, rfl⟩
    exact ⟨x, ⟨hx, hi⟩, rfl⟩
  rw [← card_image_of_injOn ((h.rank_inj r).mono (by
    exact fun x hx => (mem_filter.mp hx).1)), eq]
  have count : (A.image f).card = S.card.choose r := by
    rw [card_image_of_injOn (h.rank_inj r), card_powersetCard]
  by_cases sub : A.image f ⊆ T
  · rw [inter_eq_right.mpr sub, min_eq_right (count ▸ card_le_card sub), count]
  obtain ⟨j, hj, out⟩ := Finset.not_subset.mp sub
  have sub' : T ⊆ A.image f := fun i hi => h.initial hj (low i hi j (mem_univ _) out)
  rw [inter_eq_left.mpr sub', min_eq_left ((card_le_card sub').trans_eq count)]

end Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
