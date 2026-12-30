import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesAverage

/-!
# Bollobás’s inequality for intersecting antichains of short sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Circle

variable [Fintype J] {Z : I → Finset J}

variable [NeZero (Fintype.card J)] {σ : Numbering J}
variable {p q r : I × Fin (Fintype.card J)}


variable [Fintype I]

def price (m k : ℕ) := (1 : ℝ) / (m-1).choose (k-1)

theorem Short.bollobas (h : Short Z) :
    ∑ i, price (Fintype.card J) (Z i).card ≤ 1 := by
  let L : ℝ := Nat.factorial (Fintype.card J)
  have hl : 0 < L := by unfold L; exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ hl
  have he : L = (Fintype.card (Numbering J) : ℝ) := by
    rw [Fintype.card_numbering]
  calc
    _ = ∑ σ : Numbering J, ∑ p ∈ occurrences σ Z, (1 : ℝ) / (Z p.1).card := by
      unfold occurrences
      simp_rw [sum_filter]
      rw [sum_comm (s := (univ : Finset (Numbering J))),Fintype.sum_prod_type,mul_sum]
      exact sum_congr rfl fun i _ => (h.column_total i).symm
    _ ≤ ∑ _σ : Numbering J, (1 : ℝ) := sum_le_sum fun σ _ => h.reciprocal σ
    _ = _ := by rw [he,sum_const,card_univ,nsmul_eq_mul]

omit [NeZero (Fintype.card J)] in
theorem choose_mono_left (h : k ≤ t) (ht : t ≤ m/2) : m.choose k ≤ m.choose t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left ht)

omit [NeZero (Fintype.card J)] [Fintype I] in
theorem Short.lower_price (h : Short Z) (i : I) :
    price (Fintype.card J) (Fintype.card J / 2) ≤ price (Fintype.card J) (Z i).card := by
  have hh := h.half i
  have hp := Nat.choose_pos (by omega : (Z i).card-1 ≤ Fintype.card J-1)
  apply one_div_le_one_div_of_le (by exact_mod_cast hp)
  exact_mod_cast choose_mono_left (by omega : (Z i).card-1 ≤ Fintype.card J/2-1)
    (by omega : Fintype.card J/2-1 ≤ (Fintype.card J-1)/2)

theorem Short.size_le (h : Short Z) :
    Fintype.card I ≤ (Fintype.card J-1).choose (Fintype.card J/2-1) := by
  have hh := (sum_le_sum (s := univ) fun i _ => h.lower_price i).trans h.bollobas
  rw [sum_const,card_univ,nsmul_eq_mul,price,← mul_div_assoc,mul_one] at hh
  have hp := Nat.choose_pos (by omega : Fintype.card J/2-1 ≤ Fintype.card J-1)
  rw [div_le_iff₀ (by exact_mod_cast hp),one_mul] at hh
  exact_mod_cast hh

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
