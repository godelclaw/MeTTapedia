import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawCompare

/-!
# Splitting off a middle interval of prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {d w z z' : ℝ}

def middle (d w z : ℝ) := min w (max 0 (z-d))
def ends (d w z : ℝ) := min z d + max 0 (z-(d+w))

theorem middle_mono (d w : ℝ) : Monotone (middle d w) := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl (sub_le_sub h le_rfl))

theorem ends_mono (d w : ℝ) : Monotone (ends d w) := fun _ _ h =>
  add_le_add (min_le_min h le_rfl) (max_le_max le_rfl (sub_le_sub h le_rfl))

theorem bands (hw : 0 ≤ w) :
    middle d w z + ends d w z = z := by
  simp only [middle,ends,min_def,max_def]
  split_ifs <;> linarith

theorem middle_range (hw : 0 ≤ w) (d z : ℝ) :
    0 ≤ middle d w z ∧ middle d w z ≤ w :=
  ⟨le_min hw (le_max_left ..),min_le_left ..⟩

theorem ends_range (hd : 0 ≤ d) (hz : 0 ≤ z ∧ z ≤ 2*d+w) :
    0 ≤ ends d w z ∧ ends d w z ≤ 2*d :=
  ⟨add_nonneg (le_min hz.1 hd) (le_max_left ..),
    (add_le_add (min_le_right z d) (max_le hd (show z - (d+w) ≤ d by linarith [hz.2]))).trans
      (two_mul d).symm.le⟩

theorem ends_lo (h : z ≤ d+w) : ends d w z ≤ d := by
  rw [ends,max_eq_left (sub_nonpos.mpr h),add_zero]
  exact min_le_right ..

theorem ends_hi (h : d ≤ z) : d ≤ ends d w z := by
  rw [ends,min_eq_right h]
  exact le_add_of_nonneg_right (le_max_left ..)

theorem middle_lo (hw : 0 ≤ w) (h : z ≤ d) : middle d w z = 0 := by
  rw [middle,max_eq_left (sub_nonpos.mpr h),min_eq_right hw]

theorem middle_hi (h : d+w ≤ z) : middle d w z = w :=
  min_eq_left (le_max_of_le_right (by linarith))

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
