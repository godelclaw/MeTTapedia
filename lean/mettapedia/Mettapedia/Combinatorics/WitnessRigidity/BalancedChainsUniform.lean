import Mettapedia.Combinatorics.WitnessRigidity.BalancedChainsAdjacent
import Mathlib.Tactic.Ring

/-!
# Uniform rational mass on every layer

Give each layer total mass g and each point of that layer an equal
share. The usual transition that adds a uniformly random missing
element preserves these marginals.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
open Finset CirculationRounding
open scoped Classical

variable {m g r : ℕ}

def mass (g : ℕ) (x : Cube m) := (g : ℚ) / m.choose x.card

theorem mass_pos (pos : 0 < g) (x : Cube m) : 0 < mass g x :=
  div_pos (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr (Nat.choose_pos (rank_bound x)))

theorem mass_le (g : ℕ) (x : Cube m) : mass g x ≤ g := by
  apply div_le_self (Nat.cast_nonneg _)
  exact_mod_cast Nat.choose_pos (rank_bound x)

noncomputable def edge (g : ℕ) (x y : Cube m) : ℚ :=
  (if Up x y then mass g x / (m - x.card : ℕ) else 0) +
  (if x = univ ∧ y = ∅ then g else 0)

theorem edge_nonneg (pos : 0 < g) (x y : Cube m) : 0 ≤ edge g x y := by
  unfold edge
  apply add_nonneg
  · split
    · exact div_nonneg (mass_pos pos x).le (Nat.cast_nonneg _)
    · exact le_rfl
  · split
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem edge_out (g : ℕ) (x : Cube m) : ∑ y, edge g x y = mass g x := by
  unfold edge
  rw [sum_add_distrib, ← sum_filter, sum_const, out_count, nsmul_eq_mul]
  by_cases top : x = univ
  · subst x
    simp [mass]
  have lt := lt_of_le_of_ne (rank_bound x) (mt (top_iff x).mpr top)
  have nz : ((m - x.card : ℕ) : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.sub_pos_of_lt lt)).ne'
  simp [top, mul_div_cancel₀ _ nz]

theorem edge_agree (g : ℕ) {x y : Cube m} (h : Up x y) :
    mass g x / (m - x.card : ℕ) = mass g y / y.card := by
  rw [mass, mass, div_div, div_div]
  rw [h.2, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]

theorem edge_in (g : ℕ) (y : Cube m) : ∑ x, edge g x y = mass g y := by
  unfold edge
  rw [sum_add_distrib, ← sum_filter]
  have eq : ∑ x ∈ univ.filter (fun x => Up x y), mass g x / (m - x.card : ℕ) =
      (y.card : ℚ) * (mass g y / y.card) := by
    calc
      _ = ∑ _ ∈ univ.filter (fun x => Up x y), mass g y / y.card :=
        sum_congr rfl fun _ hx => edge_agree g (mem_filter.mp hx).2
      _ = _ := by rw [sum_const, in_count, nsmul_eq_mul]
  rw [eq]
  by_cases empty : y = ∅
  · subst y
    simp [mass]
  have nz : (y.card : ℚ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr
    (nonempty_iff_ne_empty.mpr empty))).ne'
  simp [empty, mul_div_cancel₀ _ nz]

theorem circulation (pos : 0 < g) (m : ℕ) : Flow (mass (m := m) g) g (edge g) :=
  ⟨mass_pos pos, mass_le _, edge_nonneg pos, edge_out g, edge_in g⟩

theorem moves {x y : Cube m} (pos : 0 < edge g x y) :
    Up x y ∨ x = univ ∧ y = ∅ := by
  by_cases up : Up x y
  · exact .inl up
  right
  by_contra bad
  simp [edge, up, bad] at pos

theorem no_loops (pos : 0 < m) (g : ℕ) (x : Cube m) : edge g x x = 0 := by
  have n : ¬Up x x := by simp [Up]
  have w : ¬(x = univ ∧ x = ∅) := by
    rintro ⟨eq, e⟩
    rw [top_iff, e, card_empty] at eq
    omega
  simp [edge, n, w]

end Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
