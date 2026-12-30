import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignStabilizer

/-!
# How many shifts can leave a test set sparse?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}


def bad (d : ℕ) (C A : Finset F) :=
  univ.filter fun x => d*(neighbors C A x).card < A.card

theorem shortfall {P D M B H : ℝ} (hp : 0 ≤ P) (hb : 0 ≤ B)
    (hd : 2*P ≤ D*M) (hh : D*H ≤ B) :
    (P*B)^2 ≤ D^2*(P*H-M*B)^2 := by
  rw [← mul_pow,← neg_sq (D*_)]
  apply pow_le_pow_left₀ (mul_nonneg hp hb)
  linarith only [mul_le_mul_of_nonneg_right hd hb, mul_le_mul_of_nonneg_left hh hp]

theorem Regular.tail (hr : Regular d C) (A : Finset F) :
    (bad d C A).card * A.card ≤ d^2 * Fintype.card F := by
  let P : ℝ := Fintype.card F
  let B : ℝ := A.card
  let f := fun x => (P*(neighbors C A x).card - C.card*B)^2
  have hp : 0 < P := by unfold P; exact_mod_cast Fintype.card_pos (α := F)
  rcases Nat.eq_zero_or_pos A.card with ha|ha
  · simp [ha]
  have hb : 0 < B := by unfold B; positivity
  have hh (x : F) (hx : x ∈ bad d C A) : (P*B)^2 ≤ (d:ℝ)^2 * f x :=
    shortfall hp.le hb.le (by unfold P; exact_mod_cast hr.large)
      (by unfold B; exact_mod_cast ((mem_filter.mp hx).2).le)
  have he : ((bad d C A).card:ℝ)*B ≤ (d:ℝ)^2 * P := by
    apply le_of_mul_le_mul_right _ (show 0 < P^2 * B by positivity)
    calc
      _ = ∑ _x ∈ bad d C A, (P*B)^2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ bad d C A, (d:ℝ)^2*f x := sum_le_sum hh
      _ ≤ ∑ x, (d:ℝ)^2*f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun x _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ (d:ℝ)^2*(P^3*B) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hr.variance A) (sq_nonneg _)
      _ = _ := by ring
  unfold P B at he
  exact_mod_cast he

theorem Regular.small (hr : Regular d C) (hb : Fintype.card F ≤ d^k * A.card) :
    (bad d C A).card ≤ d^(k+2) := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := F))
  calc
    _ ≤ (bad d C A).card * (d^k * A.card) := Nat.mul_le_mul_left _ hb
    _ = d^k * ((bad d C A).card * A.card) := by ring
    _ ≤ d^k * (d^2 * Fintype.card F) := Nat.mul_le_mul_left _ (hr.tail A)
    _ = _ := by rw [pow_add,mul_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
