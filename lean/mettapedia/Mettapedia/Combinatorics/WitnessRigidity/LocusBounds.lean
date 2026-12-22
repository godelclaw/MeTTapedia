import Mettapedia.Combinatorics.WitnessRigidity.LocusVolume

/-!
# Two linear lower bounds at half the witness length

The weights are positive integers. Neither estimate uses logarithms
or limiting arguments.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {m k r : ℕ}

theorem half (pos : 0 < m) (small : 2*k ≤ m)
    (h : 2^m ≤ 3^k * cost (Bit (Fin m)) (2*r)) : m < 62*r := by
  by_contra! hr
  have t := binary_weight (I := Fin m) (2*r) 32 (by decide)
  rw [Fintype.card_fin] at t
  have e : 64^m ≤ 3^k * (33^m * 32^(2*r)) := by
    calc
      _ = 2^m * 32^m := mul_pow 2 32 m
      _ ≤ _ := (Nat.mul_le_mul_right _ h).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t)
  have f := Nat.pow_le_pow_left e 62
  simp only [mul_pow,← pow_mul] at f
  have v := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k*62 ≤ 31*m)
  have w := Nat.pow_le_pow_right (by decide : 0 < 32) (by omega : 2*r*62 ≤ 2*m)
  have u := f.trans (Nat.mul_le_mul v (Nat.mul_le_mul_left _ w))
  rw [mul_comm m 62] at u
  have gap := Nat.pow_lt_pow_left (by decide : 3^31 * (33^62 * 32^2) < 64^62) pos.ne'
  simp only [mul_pow,← pow_mul] at gap
  exact gap.not_ge u

theorem ratio {a b x y c : ℕ} (q : x ≤ y) (l : a ≤ b) (h : m*x^a ≤ c*y^a) :
    m*x^b ≤ c*y^b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left q d)

theorem free_half (pos : 0 < m) (small : 2*k ≤ m)
    (h : 2^m ≤ cost (mixed (Fin m) (Fin k)) (2*r)) : m < 8*r := by
  by_contra! hr
  have t := mixed_weight (I := Fin m) (J := Fin k) (2*r) 6 (by decide)
  rw [Fintype.card_fin,Fintype.card_fin] at t
  have e : 12^m * 36^k ≤ (7^m * 43^k) * 6^(2*r) := by
    calc
      _ = 2^m * 6^(m+2*k) := by rw [pow_add,pow_mul,← mul_assoc,← mul_pow]; rfl
      _ ≤ _ := (Nat.mul_le_mul_right _ h).trans t
  have f := Nat.pow_le_pow_left e 8
  simp only [mul_pow,← pow_mul] at f
  rw [mul_right_comm (7^(m*8))] at f
  have a := ratio (by decide : 36 ≤ 43)
    (by omega : k*8 ≤ 4*m) f
  have b := a.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 6) (by omega : 2*r*8 ≤ 2*m))))
  rw [mul_comm m 8] at b
  have gap := Nat.pow_lt_pow_left (by decide : 7^8 * 6^2 * 43^4 < 12^8 * 36^4) pos.ne'
  simp only [mul_pow,← pow_mul] at gap
  exact gap.not_ge b

end Mettapedia.Combinatorics.WitnessRigidity.Locus
