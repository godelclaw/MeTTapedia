import Mettapedia.Combinatorics.WitnessRigidity.ClashOutput

/-!
# Unconditional and conditional exponential bounds for separating images
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [DecidableEq Y] [Fintype Y] {P : Input I → Y}

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
theorem unrestricted [Finite Y] (q : Quadratic P) (s : Agrees P) :
    3^Fintype.card I ≤ (P '' legal I).ncard * 2^Fintype.card I := by
  classical
  let := Fintype.ofFinite Y
  apply cancel _ _ _ _ 12 (by decide)
  exact (outputs P).trans (mul_le_mul_of_nonneg_left (signs q s) (by positivity))

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
theorem conditional [Finite Y] (q : Quadratic P) (a : Large q) :
    9^Fintype.card I ≤ (P '' legal I).ncard * 5^Fintype.card I := by
  classical
  let := Fintype.ofFinite Y
  apply cancel _ _ _ _ 12 (by decide)
  have e := mul_le_mul_of_nonneg_left (outputs P)
    (by positivity : 0 ≤ (3:ℤ)^Fintype.card I)
  rw [← mul_pow,mul_left_comm ((3:ℤ)^_)] at e
  exact e.trans (mul_le_mul_of_nonneg_left (ambient q a) (by positivity))

theorem above (m : ℕ) (g : 0 < m) (n k : ℕ) (bound : 9^m ≤ n * 5^m)
    (cap : n ≤ 3^k) : m < 2*k := by
  by_contra! e
  have a := Nat.pow_le_pow_left (bound.trans (Nat.mul_le_mul_right _ cap)) 2
  rw [mul_pow,pow_right_comm 9,pow_right_comm 5,← pow_mul 3,mul_comm k 2] at a
  have u := a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) e))
  rw [← mul_pow] at u
  exact (Nat.pow_lt_pow_left (by decide : 3 * 5^2 < 9^2) g.ne').not_ge u

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
theorem exclusion [Finite Y] {J : Type*} [Fintype J] {T : Vec J → Y}
    (a : ∀ p : Input I, (∃ z, P p = T z) ↔ Valid p.1 p.2) (q : Quadratic P) (large : Large q) (g : 0 < Fintype.card I) :
    Fintype.card I < 2 * Fintype.card J := by
  classical
  have h : P '' legal I ⊆ Set.range T := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,e⟩ := (a _).mpr hp
    exact ⟨z,e.symm⟩
  apply above _ g _ _ (conditional q large)
  apply (Set.ncard_le_ncard h (Set.finite_range T)).trans
  simpa [Vec,F,ZMod.card,Fintype.card_fun,Nat.card_eq_fintype_card] using
    Set.ncard_image_le (s := Set.univ) (f := T)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
