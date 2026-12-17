import Mettapedia.Combinatorics.WitnessRigidity.RankPrice

/-!
# Bounds at a common order of cancellation

A direction with j additional orders is charged at scale 2^j.
For small rank the filtered three-dimensional inequality applies.
Above the rank the joint support estimate alone suffices.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}
variable {n j a : ℕ}

def Pays (r j m w : ℕ) : Prop :=
  price r * (2^j * 2^m) + 2^m ≤ (w : ℚ)

theorem Family.estimate (hs : Family f Y V) (ord : V ≤ vanishing ι F (Y.card+j-1))
    (depth : 1 ≤ j) :
    2^finrank F V * (2^j * 2^Y.card) ≤
      2^finrank F V * weight f + 2^j * 2^Y.card := by
  have v : Estimate (finrank F V) (Y.card+j-1) (weight f) := hs.carries.generalized ord
  have e : 2 * 2^(Y.card+j-1) = 2^j * 2^Y.card := by
    rw [← pow_succ',show Y.card+j-1+1 = j+Y.card by omega,pow_add]
  rwa [Estimate,e] at v

theorem pays_scaled {w : ℕ} (rank : 2 ≤ r) :
    Pays r j m w ↔
      2^r * (2^j * 2^m) + 2^r * 2^m ≤ 2^r * w + 2 * (2^j * 2^m) := by
  unfold Pays
  rw [price_eq rank]
  have pos : (0:ℚ) < 2^r := pow_pos (by decide) _
  rw [← mul_le_mul_iff_right₀ pos,mul_add,← mul_assoc, mul_sub,mul_one,
    mul_div_cancel₀ _ pos.ne']
  rw [sub_mul,sub_add_eq_add_sub,sub_le_iff_le_add]
  norm_cast

theorem Family.deep (hs : Family f Y V) (ord : V ≤ vanishing ι F (Y.card+j-1))
    (dim : 2 ≤ finrank F V) (depth : finrank F V ≤ j) :
    Pays (finrank F V) j Y.card (weight f) := by
  have := hs.estimate ord (by omega)
  have := Nat.mul_le_mul_right (2^Y.card) (Nat.pow_le_pow_right (by decide : 0 < 2) depth)
  rw [pays_scaled dim]
  omega

theorem Family.first_three (hs : Family f Y V) (p : Pivot f Y)
    (ord : V ≤ vanishing ι F (Y.card+j-1)) (dim : finrank F V ≤ 3) :
    Pays (finrank F V) j Y.card (weight f) := by
  by_cases zero : finrank F V = 0
  · simpa only [Pays,zero,price_zero,zero_mul,zero_add] using
      (show (2:ℚ)^Y.card ≤ weight f by exact_mod_cast p.minimum)
  by_cases step : 3 ≤ j
  · by_cases d : 2 ≤ finrank F V
    · exact hs.deep ord d (by omega)
    have one : finrank F V = 1 := by omega
    have e := hs.estimate ord (by omega)
    have h := Nat.mul_le_mul_right (2^Y.card) (Nat.pow_le_pow_right (by decide : 0 < 2) step)
    rw [one] at e
    have u : 2^j * 2^Y.card + 4 * 2^Y.card ≤ 4 * weight f := by omega
    rw [Pays,one,price_small (by decide)]
    have t : (2:ℚ)^j * 2^Y.card + 4 * 2^Y.card ≤ 4 * weight f := by exact_mod_cast u
    norm_num
    linarith
  have z := hs.bound p dim
  have add (a : ℕ) (u : a ≤ Y.card+j-1) : finrank F (level V a) = finrank F V := by
    have sub : V ≤ vanishing ι F a := fun g hg => Vanishes.mono (ord hg) u
    rw [level,inf_eq_left.mpr sub]
  have u : finrank F V * 2^j ≤ cost V Y.card := by
    unfold cost
    interval_cases j
    · omega
    · rw [add _ (by omega)]
      omega
    rw [add _ (by omega),add (Y.card+1) (by omega)]
    omega
  have w := (Nat.mul_le_mul_right (2^Y.card) (Nat.add_le_add_right u 4)).trans z
  have t : (↑(finrank F V) * (2:ℚ)^j + 4) * 2^Y.card ≤ 4 * weight f := by exact_mod_cast w
  rw [Pays,price_small dim]
  linarith

theorem Family.base (hs : Family f ∅ V) (p : Pivot f ∅)
    (ord : V ≤ vanishing ι F (j-1)) : Pays (finrank F V) j 0 (weight f) := by
  by_cases sm : finrank F V ≤ 3
  · exact hs.first_three p (by simpa using ord) sm
  by_cases deep : finrank F V ≤ j
  · exact hs.deep (by simpa using ord) (by omega) deep
  have w : 2^j < weight f := by
    by_cases small : j ≤ 2
    · have a := Nat.pow_le_pow_right (by decide : 0 < 2) small
      have := hs.rank p
      omega
    obtain ⟨k,e⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    subst j
    exact hs.base_large p ord (by omega) (by omega)
  have v : (2:ℚ)^j+1 ≤ weight f := by exact_mod_cast Nat.succ_le_of_lt w
  rw [Pays,pow_zero,mul_one]
  exact (add_le_add_left (show price (finrank F V) * (2:ℚ)^j ≤ 2^j by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (price_lt (finrank F V)).le (show (0:ℚ) ≤ 2^j by positivity)) _).trans v

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
