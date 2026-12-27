import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeExpansion

/-!
# Exact mass of an indicator before and after centering
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable {X : Type*} [Fintype X]

def spike (S : Finset X) (a : ℝ) (x : X) := if x ∈ S then a else 0

def centered (S : Finset X) (a : ℝ) (x : X) :=
  spike S a x - (∑ y, spike S a y) / (Fintype.card X : ℝ)

theorem spike_sum (S : Finset X) (a : ℝ) :
    ∑ x, spike S a x = S.card * a := by
  simp [spike]

theorem spike_cost (S : Finset X) (a : ℝ) :
    ∑ x, |spike S a x| = S.card * |a| := by
  rw [← spike_sum]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ S <;> simp [spike,h]

theorem centered_cost (S : Finset X) (a : ℝ) :
    Fintype.card X * (∑ x, |centered S a x|) =
      2 * S.card * ((Fintype.card X : ℝ) - S.card) * |a| := by
  have hh : (S.card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ S
  by_cases hn : Fintype.card X = 0
  · have hs : S.card = 0 := Nat.eq_zero_of_le_zero ((card_le_univ S).trans hn.le)
    simp [hs,hn]
  have hp : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hn
  let f (x : X) := |(Fintype.card X : ℝ) * centered S a x|
  have outer : ∑ x ∈ univ \ S, f x =
      ((Fintype.card X : ℝ) - S.card) * (S.card * |a|) := by
    have hh' : ((Fintype.card X : ℝ) - S.card) = ((univ \ S).card : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ S),card_univ,Nat.cast_sub (card_le_univ S)]
    rw [hh',← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    have ho := (mem_sdiff.mp hx).2
    unfold f
    rw [centered,spike_sum,mul_sub,mul_div_cancel₀ _ hp]
    simp [spike,ho,abs_mul]
  have inner : ∑ x ∈ S, f x =
      S.card * (((Fintype.card X : ℝ) - S.card) * |a|) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    unfold f
    rw [centered,spike_sum,mul_sub,mul_div_cancel₀ _ hp,spike,ite_eq_left hx,← sub_mul,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hh)]
  have he : Fintype.card X * (∑ x, |centered S a x|) = ∑ x, f x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by simp [f,abs_mul]
  rw [he,← sum_sdiff (subset_univ S),outer,inner]
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
