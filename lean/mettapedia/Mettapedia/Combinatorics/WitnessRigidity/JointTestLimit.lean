import Mettapedia.Combinatorics.WitnessRigidity.JointTestSharp
import Mettapedia.Combinatorics.WitnessRigidity.JointTestHelly

/-!
# Exact Helly number for a single common binary mismatch budget
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

namespace Half
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {π : Option X × Option Y → ℝ}

variable (X Y)

/-- With one common budget, binary tests alone realize the dimension
bound. The two sides have |X|+1 and |Y|+1 worlds. Equivalently a
single test on their disjoint union reads one bit on each side. -/
theorem sharp :
    Fintype.card (Option (X × Y)) =
      (Fintype.card (Option X) - 1) * (Fintype.card (Option Y) - 1) + 1 ∧
    0 ≤ threshold X Y ∧ threshold X Y < optimum X Y ∧ optimum X Y ≤ 1 ∧
    (¬ ∃ π, Joint (half X) (half Y) π ∧ ∀ i, mean π (test i) ≤ threshold X Y) ∧
    (∀ s : Finset (Option (X × Y)), s.card < Fintype.card (Option (X × Y)) →
      ∃ π, Joint (half X) (half Y) π ∧ ∀ i ∈ s, mean π (test i) ≤ threshold X Y) := by
  refine ⟨by simp, ?_, strict_gap X Y, ?_, ?_, ?_⟩
  · rw [threshold_eq]
    have hn : (1:ℝ) ≤ Fintype.card (X × Y) := by
      exact_mod_cast Fintype.card_pos (α := X × Y)
    exact mul_nonneg two_pos.le (sub_nonneg.mpr (le_mul_of_one_le_left
      ((mass_pos X Y).trans (mass_lt X Y)).le hn))
  · rw [balance]
    linarith [base_le_one X Y, mass_pos X Y]
  · rintro ⟨π,hπ,hi⟩
    exact (strict_gap X Y).not_ge (required hπ hi)
  · intro s hs
    obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
      by_contra! h
      exact hs.not_ge (by simpa using card_le_card (show univ ⊆ s from fun i _ => h i))
    obtain ⟨π,hπ,hj⟩ := erase_feasible i
    exact ⟨π,hπ,fun j hm => (hj j (fun he => hi (he ▸ hm))).le⟩

end Half

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
