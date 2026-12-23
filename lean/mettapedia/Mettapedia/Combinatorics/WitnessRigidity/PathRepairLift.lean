import Mettapedia.Combinatorics.WitnessRigidity.PathRepairQuarter

/-!
# Lifting a whole schedule by two clocks

For middle quarters, interpose one extra tick next to the protected first tick.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}
variable {a c d j : ℤ}


theorem boost (h : Advance n (radius n+1) x y) (hj : 0 ≤ j) (ht : j ≤ 3) :
    Route (n+2) (radius n+1+1) (quarter j x) (quarter j y) := by
  have hx := standard h.left hj ht
  have hy := standard h.right hj ht
  unfold quarter at hx hy ⊢
  by_cases he : second j (x 0) = second j (y 0)
  · rw [he] at hx ⊢
    exact .single (later hx hy h.tick)
  have hd : x 0 ≠ y 0 := fun hh => he (congrArg (second j) hh)
  have hf := h.tick.first hd
  have h₁ := h.left.2.2
  have h₂ := h.right.2.2
  have hl : x 0 = 0 := by omega
  have hr : y 0 = 1 := by omega
  obtain ⟨hlb,hrb⟩ := headroom h hd
  have hs : j = 1 ∨ j = 2 := by
    unfold second at he
    split_ifs at he <;> omega
  rw [hl] at hx ⊢
  rw [hr] at hy ⊢
  rcases hs with rfl|rfl
  · have hm : Safe (n+2) (radius n+1+1) (node 0 1 1 x) := by
      apply node_safe h.left <;> omega
    exact (second_tick hx hm rfl).join (later hm hy h.tick)
  have hm : Safe (n+2) (radius n+1+1) (node 1 1 2 y) := by
    apply node_safe h.right <;> omega
  exact (later hx hm h.tick).join (second_tick hm hy rfl)

theorem lift (h : Route n (radius n+1) x y) (hj : 0 ≤ j) (ht : j ≤ 3) :
    Route (n+2) (radius n+1+1) (quarter j x) (quarter j y) := by
  induction h with
  | single h => exact boost h hj ht
  | tail _ h ih => exact ih.trans (boost h hj ht)

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
