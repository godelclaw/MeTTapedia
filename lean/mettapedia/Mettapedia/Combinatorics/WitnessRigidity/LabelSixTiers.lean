import Mettapedia.Combinatorics.WitnessRigidity.LabelSixFifths

/-!
# Six cutoff sizes within the original edit budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

theorem six_charges {s : ℕ} (hs : 0 < s) :
    (↑(4 * tick (s ≤ 24576*q) +
      4 * tick (s ≤ 32768*q) +
      2 * tick (s ≤ 49152*q) +
      2 * tick (s ≤ 65536*q) +
      1 * tick (s ≤ 98304*q) +
      3 * tick (s ≤ 131072*q)) : ℝ) ≤
      393216 * (q/s : ℝ) := by
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hs)]
  norm_cast
  by_cases h0 : s ≤ 24576*q
  · rw [tick_true h0,
      tick_true (show s ≤ 32768*q by omega),
      tick_true (show s ≤ 49152*q by omega),
      tick_true (show s ≤ 65536*q by omega),
      tick_true (show s ≤ 98304*q by omega),
      tick_true (show s ≤ 131072*q by omega)]
    norm_num
    omega
  rw [tick_false h0]
  by_cases h1 : s ≤ 32768*q
  · rw [tick_true h1,
      tick_true (show s ≤ 49152*q by omega),
      tick_true (show s ≤ 65536*q by omega),
      tick_true (show s ≤ 98304*q by omega),
      tick_true (show s ≤ 131072*q by omega)]
    norm_num
    omega
  rw [tick_false h1]
  by_cases h2 : s ≤ 49152*q
  · rw [tick_true h2,
      tick_true (show s ≤ 65536*q by omega),
      tick_true (show s ≤ 98304*q by omega),
      tick_true (show s ≤ 131072*q by omega)]
    norm_num
    omega
  rw [tick_false h2]
  by_cases h3 : s ≤ 65536*q
  · rw [tick_true h3,
      tick_true (show s ≤ 98304*q by omega),
      tick_true (show s ≤ 131072*q by omega)]
    norm_num
    omega
  rw [tick_false h3]
  by_cases h4 : s ≤ 98304*q
  · rw [tick_true h4,
      tick_true (show s ≤ 131072*q by omega)]
    norm_num
    omega
  rw [tick_false h4]
  by_cases h5 : s ≤ 131072*q
  · rw [tick_true h5]
    norm_num
    omega
  rw [tick_false h5]
  simp

theorem Affordable.cutoff (h : Affordable F q J) :
    ∃ t, 24576 ≤ t ∧ t ≤ 131072 ∧ 2 * (below F J (t*q)).card < t := by
  have he := sum_le_sum (s := J) (fun j hj => six_charges (q := q)
    ((Nat.zero_le _).trans_lt (h.large j hj)))
  rw [← mul_sum,← Nat.cast_sum]
    at he
  simp only [sum_add_distrib,← mul_sum,tick_sum] at he
  have hu : 5 * (4 * (below F J (24576*q)).card +
      4 * (below F J (32768*q)).card +
      2 * (below F J (49152*q)).card +
      2 * (below F J (65536*q)).card +
      1 * (below F J (98304*q)).card +
      3 * (below F J (131072*q)).card) < 6 * 393216 := by
    have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 5))
      (show 5 * (393216 * (∑ j ∈ J, share q (F j))) < 6 * 393216 from by
        linarith only [h.bound])
    exact_mod_cast hh
  by_contra! hn
  have h0 := hn 24576 (by decide) (by decide)
  have h1 := hn 32768 (by decide) (by decide)
  have h2 := hn 49152 (by decide) (by decide)
  have h3 := hn 65536 (by decide) (by decide)
  have h4 := hn 98304 (by decide) (by decide)
  have h5 := hn 131072 (by decide) (by decide)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
