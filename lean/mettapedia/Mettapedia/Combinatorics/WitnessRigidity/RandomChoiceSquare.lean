import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceBounds
import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceArithmetic

/-!
# Almost every square table can pass the separate tests and fail joint choice
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical


theorem price {t : ℕ} (ht : 10 ≤ t) :
    error (t*2^t) (2^t) (2*t) ≤ (3*(t:ℚ)+1)/2^t := by
  have he : (1/2 : ℚ)^(2*t) = (1/4 : ℚ)^t := by
    rw [pow_mul]
    norm_num
  rw [error,he]
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (row_small ht) (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left (col_small ht) (by positivity))) ?_
  have h : (2:ℚ)^t * (1/4 : ℚ)^t = (1:ℚ)/2^t := by
    rw [← mul_pow,show (2:ℚ) * (1/4) = 1/2 by norm_num,div_pow,one_pow]
  push_cast
  apply le_of_eq
  calc
    _ = (3*(t:ℚ)+1) * (2^t * (1/4)^t) := by ring
    _ = _ := by rw [h];ring

/-- All entries are independent fair bits. There are t·2^t pairs of requests,
and 2^t groups with 2t answers in each. -/
abbrev Square (t : ℕ) := Table (Fin (t*2^t)) (Fin (2^t)) (Fin (2*t))

theorem square_size (t : ℕ) :
    Fintype.card (Fin (t*2^t) × Bool) = 2*t*2^t ∧
    Fintype.card (Fin (2^t) × Fin (2*t)) = 2*t*2^t := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  constructor <;> ring

theorem typical (t : ℕ) (ht : 10 ≤ t) :
    1 - (3*(t:ℚ)+1)/2^t ≤ prob (fun z : Square t => Gap z) := by
  have h : 0 < t := by omega
  let _ : NeZero (t * 2^t) := ⟨by positivity⟩
  have hu := general (A := Fin (t*2^t)) (B := Fin (2^t)) (W := Fin (2*t))
  simp only [Fintype.card_fin] at hu
  exact (sub_le_sub_left (price ht) _).trans hu

theorem numerical : (993:ℚ)/1024 ≤ prob (fun z : Square 10 => Gap z) := by
  exact le_trans (by norm_num) (typical 10 le_rfl)

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
