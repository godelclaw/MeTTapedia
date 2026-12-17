import Mettapedia.Combinatorics.WitnessRigidity.ClashAntipodal

/-!
# Excluding half rate with mixed first-input and witness terms

The homogeneous part of the witness map may be a field square in
any extension degree. The linear part can depend on all first inputs.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y] [Fintype Y]
  [Fintype I] [DecidableEq I] [Fintype Z] [AddCommGroup Z] [Module F Z]
  {P : Input I → Y} {T : Vec I × Z → Y}

theorem numerical (m k : ℕ) (g : 19 ≤ m) (e : 9^m ≤ (5:ℕ)^m * (2 * 3^k)) : m < 2*k := by
  by_contra! h
  have v := Nat.pow_le_pow_left e 2
  rw [mul_pow,mul_pow,pow_right_comm 9,pow_right_comm 5,← pow_mul 3,mul_comm k 2] at v
  have r := v.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 3) h)))
  rw [mul_left_comm,← mul_pow] at r
  suffices w : 2^2 * (5^2*3)^m < (9^2)^m by exact w.not_ge r
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [pow_add,pow_add (9^2),← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide : 2^2 * (5^2*3)^19 < (9^2)^19)
    (Nat.pow_le_pow_left (by decide) j) (by positivity)

theorem half (p : Quadratic P) (t : Quadratic T)
    (s : ∀ x, Signs x → ∀ y, ∃ z, P (x,y) = T (x,z))
    (r : Large p) (e : Antipodal (pure T)) (g : 19 ≤ Fintype.card I) :
    Fintype.card I < 2 * finrank F Z := by
  have b := (cost_bound p t s r).trans
    (mul_le_mul_of_nonneg_left (two e) (by positivity))
  rw [pow_card Z] at b
  apply numerical _ _ g
  exact_mod_cast b

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
