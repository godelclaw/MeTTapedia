import Mettapedia.Combinatorics.WitnessRigidity.LabelHalf

/-!
# A strict harmonic estimate and the number of smaller columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

structure Affordable (F : K → Finset Y) (q : ℕ) (J : Finset K) : Prop where
  bound : 5 * ∑ j ∈ J, share q (F j) < 6
  large : ∀ j ∈ J, q < (F j).card

theorem Affordable.sub (h : Affordable F q J) (hs : U ⊆ J) : Affordable F q U :=
  ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => share_pos _ _)) (by norm_num)) h.bound,
    fun j hj => h.large j (hs hj)⟩

theorem Affordable.harmonic (h : Affordable F q J) (hj : J.Nonempty) :
    5 * J.card ^ 2 * q < 6 * ∑ j ∈ J, (F j).card := by
  let g (j : K) := ((F j).card : ℝ)
  have he (j) (hj : j ∈ J) : 0 < g j := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (h.large j hj))
  have hs : 0 < ∑ j ∈ J, g j := sum_pos he hj
  have hh := sq_sum_div_le_sum_sq_div J (fun _ => (1 : ℝ)) he
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hl := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) q)
  rw [← mul_div_assoc,mul_sum] at hl
  simp only [← mul_div_assoc,mul_one] at hl
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 5)) h.bound
  rw [← mul_div_assoc,div_lt_iff₀ hs] at ht
  unfold g at ht
  rw [← Nat.cast_sum] at ht
  rw [mul_comm (q : ℝ)] at ht
  rw [mul_assoc]
  exact_mod_cast ht

def smallerColumns (F : K → Finset Y) (J : Finset K) (j : K) :=
  J.filter (fun i => (F i).card < (F j).card)

theorem ranks (F : K → Finset Y) (J : Finset K) :
    2 * ∑ j ∈ J, (smallerColumns F J j).card + J.card ≤ J.card ^ 2 := by
  let p (i j : K) := tick ((F i).card < (F j).card)
  have he (i j : K) : p i j + p j i + tick (i = j) ≤ 1 := by
    by_cases h : i = j
    · simp [p,h]
    unfold p
    rw [tick_false h]
    rcases lt_trichotomy (F i).card (F j).card with hl|hl|hl <;> simp [hl] <;> exact tick_false (by omega)
  have hh := sum_le_sum (s := J) fun i hi => sum_le_sum (s := J) fun j _ => he i j
  have hc : ∑ i ∈ J, ∑ j ∈ J, tick (i = j) = J.card := by
    apply Eq.trans (sum_congr rfl fun i hi =>
      show ∑ j ∈ J, tick (i = j) = 1 by
        rw [tick_sum,card_eq_one]
        exact ⟨i,by ext j;simp [eq_comm];grind⟩)
    simp
  simp only [sum_add_distrib] at hh
  rw [hc,sum_comm (f := p)] at hh
  simp only [p,tick_sum,sum_const,smul_eq_mul,mul_one] at hh
  unfold smallerColumns
  rw [sq,two_mul]
  exact hh

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
