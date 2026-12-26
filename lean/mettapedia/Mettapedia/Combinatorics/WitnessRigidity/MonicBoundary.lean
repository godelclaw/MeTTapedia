import Mettapedia.Combinatorics.WitnessRigidity.MonicCriterion
import Mettapedia.Combinatorics.WitnessRigidity.LaurentSharp

/-!
# The threshold is sharp

A four by four matrix of ones and a single variable has rank
three in characteristic two and rank four in every other
characteristic. The threshold two in field_independence is optimal.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Monic
open Matrix

def border {F : Type*} (o x : F) : Matrix (Fin 4) (Fin 4) F :=
  !![o,o,o,o; o,o,x,x; o,x,o,x; o,x,x,o]

variable {F : Type*} [Field F] {x : F}

theorem border_det (x : F) : (border 1 x).det = 2 * (x-1)^3 := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, border]
  ring

theorem border_char_two (ne : x ≠ 1) (ch : (2 : F) = 0) : (border 1 x).rank = 3 := by
  let f : Fin 3 → Fin 4 := Fin.castSucc
  have det : ((border 1 x).submatrix f f).det = -(x-1)^2 := by
    simp [det_fin_three, f, border]
    ring
  have nz : ((border 1 x).submatrix f f).det ≠ 0 := by
    rw [det]
    exact neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr ne))
  apply le_antisymm
  · apply Laurent.equation_bound _ 1 1
    have d : 1+1 = (0 : F) := by simpa [one_add_one_eq_two] using ch
    have dx : x+x = 0 := by rw [← two_mul, ch, zero_mul]
    intro i
    fin_cases i <;> simp [border, d, dx] <;> linear_combination d + dx
  · exact (Fintype.card_fin 3).symm.trans_le
      ((rank_of_det_ne_zero nz).symm.trans_le (rank_submatrix_le _ _ _))

theorem border_rank_other (ne : x ≠ 1) (ch : (2 : F) ≠ 0) : (border 1 x).rank = 4 := by
  have nz : (border 1 x).det ≠ 0 := by
    rw [border_det]
    exact mul_ne_zero ch (pow_ne_zero _ (sub_ne_zero.mpr ne))
  exact (rank_of_det_ne_zero nz).trans (Fintype.card_fin _)

variable (K : Type*) [Field K]

theorem border_matrix : matrix K (border (0 : ℤ) 1) = border 1 (entry K (1 : ℤ)) := by
  have one : entry K (0 : ℤ) = 1 := by
    rw [entry, show X K (0 : ℤ) = 1 from rfl, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,border,one]

open scoped Classical in
theorem boundary :
    (matrix K (border (0 : ℤ) 1)).rank = if (2 : K) = 0 then 3 else 4 := by
  classical
  rw [border_matrix]
  have ne : entry K (1 : ℤ) ≠ 1 := by
    have one : entry K (0 : ℤ) = 1 := by
      rw [entry, show X K (0 : ℤ) = 1 from rfl, map_one]
    exact (entry_injective K).ne one_ne_zero |>.trans_eq one
  let ι := (algebraMap (AddMonoidAlgebra K ℤ) (Frac K ℤ)).comp
    (algebraMap K (AddMonoidAlgebra K ℤ))
  have ch : (2 : Frac K ℤ) = 0 ↔ (2 : K) = 0 := by
    have two : ι (2 : K) = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    rw [← two]
    exact map_eq_zero_iff ι ι.injective
  split
  · exact border_char_two ne (ch.mpr ‹_›)
  · exact border_rank_other ne (mt ch.mp ‹_›)

end Mettapedia.Combinatorics.WitnessRigidity.Monic
