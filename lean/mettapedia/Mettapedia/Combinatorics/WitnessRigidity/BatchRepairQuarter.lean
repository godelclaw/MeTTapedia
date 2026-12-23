import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairStep

/-!
# Two coarser layers cost just one extra unit of error
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem scale (h : Batch n r L x y) (hL : 2 ≤ L) {j : ℤ} (hj : 0 ≤ j) (ht : j ≤ 3) :
    Batch (n+2) (r+1) L (quarter j x) (quarter j y) := by
  have hx := h.left.2.2
  have hy := h.right.2.2
  have hh := h.grows 0 (Nat.zero_le _)
  have he : second j (x 0) ≤ second j (y 0) ∧ second j (y 0) ≤ second j (x 0)+1 := by
    unfold second
    split_ifs <;> omega
  refine ⟨standard h.left hj ht,standard h.right hj ht,?_,?_,fun h => False.elim (h rfl)⟩
  · rintro (_|_|i) hi
    · exact le_rfl
    · exact he.1
    exact add_le_add_left (h.grows i (by omega)) _
  unfold quarter
  rw [node_dist]
  by_cases hd : x 0 = y 0
  · rw [hd,sub_self,Int.natAbs_zero,zero_add]
    exact h.size
  rw [h.single hd]
  omega

theorem times_four (h : Sweep n r L x y) (hL : 2 ≤ L) {j : ℤ} (hj : 0 ≤ j) (ht : j ≤ 3) :
    Sweep (n+2) (r+1) L (quarter j x) (quarter j y) := by
  induction h with
  | single h => exact .single (scale h hL hj ht)
  | tail _ h ih => exact ih.tail (scale h hL hj ht)

theorem grow (h : Sweep n r L 0 finish) (hr : 0 < r) (hL : 2 ≤ L) :
    Sweep (n+2) (r+1) L 0 finish := by
  have h₀ := times_four (j := 0) h hL (by decide) (by decide)
  have h₁ := times_four (j := 1) h hL (by decide) (by decide)
  have h₂ := times_four (j := 2) h hL (by decide) (by decide)
  have h₃ := times_four (j := 3) h hL (by decide) (by decide)
  rw [left_end,first_join] at h₀
  rw [last_join] at h₂
  rw [right_end] at h₃
  exact ((h₀.trans h₁).tail (center_batch hr (by omega) n)).trans (h₂.trans h₃)

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
