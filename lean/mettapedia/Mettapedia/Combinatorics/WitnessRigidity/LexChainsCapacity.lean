import Mettapedia.Combinatorics.WitnessRigidity.LexChainsSystems
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting and attaining the union of a prescribed number of chains

The upper bound uses only strictness of the rank. Balanced sections
attain it for every number of chains, including zero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

variable [PartialOrder X] [LinearOrder A] [Fintype X] [Fintype A]
  {r : X → A} {c : I → A → X}

def volume (r : X → A) (g d : ℕ) :=
  ∑ a, min g (d * (level r a).card)

omit [PartialOrder X] [Fintype X] in
theorem count (r : X → A) (D : Finset X) :
    D.card = ∑ a, (D.filter (fun x => r x = a)).card :=
  card_eq_sum_card_fiberwise (f := r) (fun _ _ => mem_univ _)

omit [PartialOrder X] in
theorem bound {D : Finset X} (p : X → ℕ) (small : ∀ x ∈ D, p x < g)
    (sep : ∀ x ∈ D, ∀ y ∈ D, p x = p y → r x = r y → x = y) :
    D.card ≤ volume r g 1 := by
  rw [count r D]
  refine sum_le_sum fun a _ => le_min ?_ ?_
  · rw [← card_range g]
    apply card_le_card_of_injOn p
    · exact fun x hx => mem_range.mpr (small x (mem_filter.mp hx).1)
    intro x hx y hy eq
    obtain ⟨mx,ex⟩ := mem_filter.mp hx
    obtain ⟨my,ey⟩ := mem_filter.mp hy
    exact sep x mx y my eq (ex.trans ey.symm)
  · rw [one_mul]
    exact card_le_card (filter_subset_filter _ (subset_univ _))

omit [Fintype X] [Fintype A] in
theorem eq_of_comparable (hr : StrictMono r) {x y : X}
    (cmp : x ≤ y ∨ y ≤ x) (eq : r x = r y) : x = y := by
  by_contra ne
  rcases cmp with le | le
  · exact (hr (lt_of_le_of_ne le ne)).ne eq
  · exact (hr (lt_of_le_of_ne le (Ne.symm ne))).ne eq.symm

noncomputable def points [Fintype I] (r : X → A) (c : I → A → X) :=
  univ.filter (fun x => (visitors r c x).Nonempty)

theorem Family.attains [Fintype I] (h : Family r c) :
    (points r c).card = volume r (Fintype.card I) 1 := by
  rw [count r]
  apply sum_congr rfl
  intro a _
  rw [one_mul, ← mul_one (level r a).card, ← h.level_count a 1]
  have eq : (points r c).filter (fun x => r x = a) =
      (level r a).filter (fun x => (visitors r c x).Nonempty) := by
    ext x
    simp [points, level, and_comm]
  have ones := sum_boole (R := ℕ) (fun x => (visitors r c x).Nonempty) (level r a)
  simp only [Nat.cast_id] at ones
  rw [eq, ← ones]
  apply sum_congr rfl
  intro x _
  simp only [← card_pos]
  split <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
