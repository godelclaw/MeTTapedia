import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitPower
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tensor powers of a rank certificate over an arbitrary field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset
open scoped Classical

variable {K I W X Y : Type*} [Field K] [Fintype I] [DecidableEq I]

def power (A : Matrix W X K) (I : Type*) [Fintype I] : Matrix (I → W) (I → X) K :=
  of (fun u x => ∏ i, A (u i) (x i))

theorem power_mul [Fintype X] (A : Matrix W X K) (B : Matrix X Y K) :
    power (A * B) I = power A I * power B I := by
  ext u x
  simp only [power,of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

omit [DecidableEq I] in
theorem power_one [DecidableEq X] :
    power (1 : Matrix X X K) I = 1 := by
  ext u v
  by_cases e : u = v
  · subst u
    simp [power]
  have ne : ∃ i, u i ≠ v i := Function.ne_iff.mp e
  obtain ⟨i,hi⟩ := ne
  rw [power,of_apply,Finset.prod_eq_zero (mem_univ i) (by exact one_apply_ne hi),
    one_apply_ne e]

theorem power_upper [Fintype Y] [Fintype X] {A : Matrix W X K}
    (L : Matrix W Y K) (R : Matrix Y X K) (h : L * R = A) :
    (power A I).rank ≤ Fintype.card Y ^ Fintype.card I := by
  rw [← h,power_mul,← Fintype.card_fun]
  exact (rank_mul_le_left ..).trans (rank_le_card_width _)

theorem power_lower [Fintype Y] [DecidableEq Y] [Fintype W] [Fintype X] {A : Matrix W X K}
    (L : Matrix Y W K) (R : Matrix X Y K) (h : L * A * R = 1) :
    Fintype.card Y ^ Fintype.card I ≤ (power A I).rank := by
  have le : (power (L * A * R) I).rank ≤ (power A I).rank := by
    rw [power_mul,power_mul]
    exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  simpa only [h,power_one,rank_one,Fintype.card_fun] using le

theorem scaled [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (A B : Matrix W X K) (r : W → K) (c : X → K)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0)
    (h : ∀ i j, B i j = r i * A i j * c j) : B.rank = A.rank := by
  have e : B = diagonal r * A * diagonal c := by
    ext i j
    rw [h,mul_diagonal,diagonal_mul]
  rw [e,rank_mul_eq_left_of_det_ne_zero,rank_mul_eq_right_of_det_ne_zero]
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hc j)

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
