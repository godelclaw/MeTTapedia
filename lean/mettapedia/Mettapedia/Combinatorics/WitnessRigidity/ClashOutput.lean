import Mettapedia.Combinatorics.WitnessRigidity.ClashSums

/-!
# From collisions to the number of outputs on legal inputs
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [DecidableEq Y] [Fintype Y] {P : Input I → Y}

omit [Module F Y] [AddCommGroup Y] in
theorem outputs (P : Input I → Y) :
    (36:ℤ)^Fintype.card I ≤ (P '' legal I).ncard * count (P ∘ full) := by
  classical
  let S := (P '' legal I).toFinset
  have v (p : (I → Bool) × Vec I) : (P ∘ full) p ∈ S :=
    Set.mem_toFinset.mpr ⟨_,signs_valid (digits_ne p.1) p.2,rfl⟩
  have u := size _ S v
  rw [Set.ncard_eq_toFinset_card']
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Vec,F,ZMod.card,
    ← mul_pow,Nat.cast_pow] at u
  rw [pow_right_comm] at u
  exact u

theorem signs (q : Quadratic P) (s : Agrees P) :
    count (P ∘ full) ≤ (24:ℤ)^Fintype.card I := by
  apply (row (P ∘ full)).trans
  change _ * (∑ b, count (fun y => P (digits b,y))) ≤ _
  rw [pairs P digits,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  have v : ((∑ d, overlap P full d : ℕ) : ℤ) ≤ 12^Fintype.card I := by
    exact_mod_cast sign_total q s
  exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℤ)^Fintype.card I)).trans_eq
    (by rw [← mul_pow]; norm_num)

theorem ambient (q : Quadratic P) (a : Large q) :
    3^Fintype.card I * count (P ∘ full) ≤ (60:ℤ)^Fintype.card I := by
  apply (compare_all q).trans
  rw [pairs P (fun x => x)]
  have v : ((∑ d, overlap P id d : ℕ) : ℤ) ≤ 15^Fintype.card I := by
    exact_mod_cast all_total q a
  exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (4:ℤ)^Fintype.card I)).trans_eq
    (by rw [← mul_pow]; norm_num)

theorem cancel (m n a b k : ℕ) (p : 0 < k)
    (u : ((a:ℤ) * k)^m ≤ n * ((b:ℤ)*k)^m) : a^m ≤ n * b^m := by
  rw [mul_pow,mul_pow,← mul_assoc] at u
  exact_mod_cast le_of_mul_le_mul_right u (by exact_mod_cast Nat.pow_pos p : 0 < (k:ℤ)^m)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
