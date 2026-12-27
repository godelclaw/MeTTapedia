import Mettapedia.Combinatorics.WitnessRigidity.MarkedVolumeInduction

/-!
# Exact exponential comparison and its two sources of strictness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

theorem scale (k u : ℕ) :
    ((3^(k+u) * 2^k)^3)^4 ≤ (2^(3*k+2*u))^4 * (81^k * 13^u)^3 ∧
    (((3^(k+u) * 2^k)^3)^4 = (2^(3*k+2*u))^4 * (81^k * 13^u)^3 → u = 0) := by
  have swap (a b c : ℕ) : (a^b)^c = (a^c)^b := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have left : ((3^(k+u) * 2^k)^3)^4 = (6^12)^k * (3^12)^u := by
    rw [pow_add,mul_right_comm,← mul_pow,← pow_mul,mul_pow,swap _ k,swap _ u]
    norm_num
  have right : (2^(3*k+2*u))^4 * (81^k * 13^u)^3 =
      (6^12)^k * (2^8 * 13^3)^u := by
    rw [pow_add,pow_mul,pow_mul,mul_pow,mul_pow,mul_mul_mul_comm,
      swap _ k 4,swap _ k 3,swap _ u 4,swap _ u 3,← mul_pow,← mul_pow]
    norm_num
  rw [left,right]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) u)
  intro eq
  by_contra ne
  exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide : 3^12 < 2^8 * 13^3) ne)
    (by positivity : 0 < (6^12)^k)).ne eq

theorem upper {k u n C : ℕ} (size : 3*k+2*u ≤ n) (vol : 81^k*13^u ≤ C^4) :
    (3^(k+u) * 2^k)^3 ≤ 2^n * C^3 ∧
    ((3^(k+u) * 2^k)^3 = 2^n * C^3 → u = 0 ∧ n = 3*k+2*u) := by
  obtain ⟨le,tight⟩ := scale k u
  have mid := le.trans (Nat.mul_le_mul_right ((81^k * 13^u)^3)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) size) 4))
  have top := mid.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vol 3))
  have eqn : (2^n)^4 * (C^4)^3 = (2^n * C^3)^4 := by ring
  refine ⟨(Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (top.trans_eq eqn),?_⟩
  intro eq
  have rev := (eqn.trans (congrArg (· ^ 4) eq.symm)).le
  have back := (Nat.mul_le_mul_left ((2^n)^4) (Nat.pow_le_pow_left vol 3)).trans rev
  have e := le_antisymm le ((Nat.mul_le_mul_right ((81^k * 13^u)^3)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) size) 4)).trans back)
  refine ⟨tight e,le_antisymm ?_ size⟩
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h) (by decide : 4 ≠ 0))
    (by positivity : 0 < (81^k * 13^u)^3)).not_ge (back.trans le)

end Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
