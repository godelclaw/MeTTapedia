import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCuts

/-!
# Averaging prefix occurrences over all rotations and numberings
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


def rotations (z : Fin (Fintype.card J)) : Numbering J ≃ Numbering J :=
  Equiv.equivCongr (Equiv.refl J) (Equiv.subRight z)

theorem shift_sum (Z : I → Finset J) (i : I) (z : Fin (Fintype.card J)) :
    ∑ σ : Numbering J, (if Occurs σ Z (i,z) then (1 : ℝ) / (Z i).card else 0) =
      (Nat.factorial (Z i).card : ℝ) * Nat.factorial (Fintype.card J - (Z i).card)
        * (1 / (Z i).card) := by
  let S := Z i
  calc
    _ = ∑ σ : Numbering J, if Numbering.IsPrefix σ S then (1 : ℝ) / S.card else 0 := by
      refine Fintype.sum_equiv (rotations z) _ _ (fun σ => ?_)
      exact if_congr Iff.rfl rfl rfl
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      change ((Numbering.prefixed S).card : ℝ) * _ = _
      rw [Numbering.card_prefixed,Nat.cast_mul]

theorem circle_factor (hk : 0 < k) (hm : k ≤ m) :
    (m : ℝ) * (Nat.factorial k * (Nat.factorial (m-k) : ℝ) * (1 / k)) =
    Nat.factorial m * ((1 : ℝ) / (m-1).choose (k-1)) := by
  have hp := Nat.choose_pos (by omega : k-1 ≤ m-1)
  have he : m * (m-1).choose (k-1) = m.choose k * k := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ m),Nat.sub_add_cancel hk] using
      Nat.add_one_mul_choose_eq (m-1) (k-1)
  have hn : m * (k.factorial * (m-k).factorial) * (m-1).choose (k-1) =
      m.factorial * k := by
    rw [← Nat.choose_mul_factorial_mul_factorial hm]
    linear_combination k.factorial * (m-k).factorial * he
  field_simp
  rw [← mul_assoc, mul_comm m.factorial k] at hn
  exact_mod_cast hn

theorem Short.column_total (h : Short Z) (i : I) :
    ∑ z : Fin (Fintype.card J), ∑ σ : Numbering J,
        (if Occurs σ Z (i,z) then (1 : ℝ) / (Z i).card else 0) =
      Nat.factorial (Fintype.card J) *
        ((1 : ℝ) / (Fintype.card J-1).choose ((Z i).card-1)) := by
  simp_rw [shift_sum]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact circle_factor (h.pos _) (card_le_univ _)

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
