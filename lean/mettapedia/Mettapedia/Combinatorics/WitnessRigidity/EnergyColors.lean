import Mettapedia.Combinatorics.WitnessRigidity.EnergyExtreme

/-!
# A lower bound on the number of accepted outputs

The output alphabet may be arbitrary and the accepting set need not
come from polynomial tests.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [Fintype Y] [DecidableEq Y] {P : (I → Site) → Y}

theorem scale_floor (m : ℕ) (u : ℕ) :
    ((14:ℤ)^m)^2 ≤ u * (144:ℤ)^m ↔ 49^m ≤ u * 36^m := by
  have a : ((14:ℤ)^m)^2 = 49^m * 4^m := by rw [pow_right_comm,← mul_pow]; norm_num
  have b : (144:ℤ)^m = 36^m * 4^m := by rw [← mul_pow]; norm_num
  rw [a,b,← mul_assoc,mul_le_mul_iff_left₀ (by positivity : 0 < (4:ℤ)^m)]
  norm_cast

theorem colors (h : Quadratic P) (A : Finset Y) (s : ∀ a, P a ∈ A ↔ allowed a) :
    49^Fintype.card I ≤ A.card * 36^Fintype.card I := by
  have u := on_subset P (weight score) A
  simp_rw [s] at u
  rw [total_score] at u
  exact (scale_floor _ _).mp (u.trans (mul_le_mul_of_nonneg_left (ceiling h) (by positivity)))

theorem code_size {Z : Type*} [Fintype Z] (h : Quadratic P) (T : Z → Y)
    (s : ∀ a, (∃ z, P a = T z) ↔ allowed a) :
    49^Fintype.card I ≤ Fintype.card Z * 36^Fintype.card I := by
  let A := univ.image T
  have m (a) : P a ∈ A ↔ allowed a := by
    rw [← s]
    simp [A,eq_comm]
  exact (colors h A m).trans
    (Nat.mul_le_mul_right _ (card_image_le.trans (card_univ (α := Z)).le))

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
