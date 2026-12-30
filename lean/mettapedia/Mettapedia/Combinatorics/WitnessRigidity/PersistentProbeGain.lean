import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePairs

/-!
# A sharp numerical envelope for loads under a set pairs certificate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}


def gain (t D m : ℕ) := m.choose t * (D-m)
def pivot (t D : ℕ) := t*(D+1)/(t+1)
def peak (t D : ℕ) := gain t D (pivot t D)

theorem pivot_le (t D : ℕ) : pivot t D ≤ D := by
  rw [pivot,Nat.div_le_iff_le_mul_add_pred (by omega : 0 < t+1)]
  rw [Nat.add_sub_cancel]
  nlinarith

theorem pivot_iff : m ≤ pivot t D ↔ (t+1)*m ≤ t*(D+1) := by
  rw [pivot,Nat.le_div_iff_mul_le (by omega : 0 < t+1),mul_comm m]

theorem gain_step (t D m : ℕ) :
    (m+1-t) * gain t D (m+1) = m.choose t * ((m+1)*(D-(m+1))) := by
  rw [gain,← mul_assoc,mul_comm (m+1-t),← Nat.choose_mul_succ_eq,mul_assoc]

theorem gain_left (h : m+1 ≤ pivot t D) : gain t D m ≤ gain t D (m+1) := by
  by_cases hh : m < t
  · simp [gain,Nat.choose_eq_zero_of_lt hh]
  have hl := pivot_iff.mp h
  have ha := h.trans (pivot_le t D)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1-t by omega)
  rw [gain_step,gain,mul_left_comm]
  apply Nat.mul_le_mul_left
  zify [ha,show m ≤ D by omega,show t ≤ m+1 by omega] at hl ⊢
  linarith

theorem gain_right (h : pivot t D ≤ m) : gain t D (m+1) ≤ gain t D m := by
  by_cases hh : m+1 < t
  · simp [gain,Nat.choose_eq_zero_of_lt hh]
  by_cases ha : D < m+1
  · simp [gain,Nat.sub_eq_zero_of_le ha.le]
  have hl : ¬ (t+1)*(m+1) ≤ t*(D+1) := mt pivot_iff.mpr (by omega)
  have he : t ≤ m := by
    by_contra ht
    have := Nat.mul_le_mul_left t (show m+1 ≤ D by omega)
    exact hl (by nlinarith)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1-t by omega)
  rw [gain_step,gain,mul_left_comm (m+1-t)]
  apply Nat.mul_le_mul_left
  zify [show m+1 ≤ D by omega,show m ≤ D by omega,show t ≤ m+1 by omega] at hl ⊢
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
