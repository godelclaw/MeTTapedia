import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthRows

/-!
# Counting coordinate tests with small pairwise agreement and disagreement
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {I J R L : Type*} [Fintype I] [Fintype R]
variable {m b k : ℕ} {x y z : Bits I}

def count (u : R → Row I) (x y : Bits I) (d : Bool) :=
  (univ.filter fun r => same x y (u r) = d).card

def price (u : R → Row I) (x y : Bits I) (d : Bool) :=
  ∏ r, fee x y d (u r)

theorem exact_price (u : R → Row I) (x y : Bits I) (d : Bool) :
    price u x y d =
      6^count u x y d * 4^(Fintype.card R - count u x y d) := by
  let p (r : R) := same x y (u r) = d
  have he : (univ.filter fun r => ¬p r).card = Fintype.card R - count u x y d := by
    have := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ] at this
    change _ = _ - (univ.filter p).card
    omega
  unfold price
  rw [← prod_filter_mul_prod_filter_not univ p]
  have ha : (∏ r ∈ univ.filter p, fee x y d (u r)) = ∏ _r ∈ univ.filter p, (6:ℕ) :=
    prod_congr rfl fun _ h => ite_eq_left (mem_filter.mp h).2
  have hb : (∏ r ∈ univ.filter (fun r => ¬p r), fee x y d (u r)) =
      ∏ _r ∈ univ.filter (fun r => ¬p r), (4:ℕ) :=
    prod_congr rfl fun _ h => ite_eq_right (mem_filter.mp h).2
  rw [ha,hb,prod_const,prod_const,he]
  rfl

theorem large_price {u : R → Row I} {d : Bool} (hr : Fintype.card R = 200*b)
    (h : 120*b ≤ count u x y d) :
    (6^120*4^80)^b ≤ price u x y d := by
  let t := count u x y d
  have ht : t ≤ 200*b := (card_le_univ _).trans_eq hr
  have he : 80*b = (t-120*b) + (200*b-t) := by change 120*b ≤ t at h;omega
  rw [exact_price,hr,mul_pow,← pow_mul,← pow_mul,he,pow_add,← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 6^(120*b) * 6^(t-120*b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le h]

def loadPair (u : R → Row I) (z : Bits I × Bits I × Bool) :=
  if z.1 = z.2.1 then 0 else price u z.1 z.2.1 z.2.2

theorem total (R : Type*) [Fintype R] (z : Bits I × Bits I × Bool) :
    (∑ u : R → Row I, loadPair u z) ≤
      5^Fintype.card R * Fintype.card (R → Row I) := by
  by_cases h : z.1 = z.2.1
  · simp [loadPair,h]
  · simpa only [loadPair,ite_eq_right h,price] using (product h z.2.2 R).le

theorem numeric (hb : 0 < b) :
    2^b * (2^b*2) * 5^(200*b) < (6^120*4^80)^b := by
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left (by decide :
    2*(2*2)*5^200 < 6^120*4^80) hb.ne')
  rw [mul_pow,mul_pow,mul_pow,pow_mul]
  have hh : 2 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  gcongr

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
