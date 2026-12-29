import Mettapedia.Combinatorics.WitnessRigidity.LabelTightHall

/-!
# Four thresholds leave space for a nonempty reserve at equality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

theorem four_charges {s b : ℕ} (hs : 0 < s) :
    (↑(6 * tick (s ≤ b*q) + 2 * tick (s ≤ 2*b*q) + tick (s ≤ 3*b*q) +
      3 * tick (s ≤ 4*b*q)) : ℝ) ≤ 12 * (b:ℝ) * (q/s : ℝ) := by
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hs)]
  norm_cast
  simp only [mul_assoc]
  by_cases h : s ≤ b*q
  · rw [tick_true h,tick_true (show s ≤ 2*(b*q) by omega),
      tick_true (show s ≤ 3*(b*q) by omega), tick_true (show s ≤ 4*(b*q) by omega)]
    norm_num;omega
  rw [tick_false h]
  by_cases hh : s ≤ 2*(b*q)
  · rw [tick_true hh,tick_true (show s ≤ 3*(b*q) by omega),tick_true
      (show s ≤ 4*(b*q) by omega)]
    norm_num;omega
  rw [tick_false hh]
  by_cases hu : s ≤ 3*(b*q)
  · rw [tick_true hu,tick_true (show s ≤ 4*(b*q) by omega)]
    norm_num;omega
  rw [tick_false hu]
  by_cases he : s ≤ 4*(b*q) <;> simp [he]
  omega

theorem Tight.cutoff (h : Tight F q J) {b : ℕ} (hb : 24 < b) :
    ∃ t, b ≤ t ∧ t ≤ 4*b ∧ 2 * ((below F J (t*q)).card+1) < t := by
  have he := sum_le_sum (s := J) (fun j hj => four_charges (b := b) (q := q)
    ((Nat.zero_le _).trans_lt (h.large j hj)))
  rw [← mul_sum,← Nat.cast_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,tick_sum,tick_sum,tick_sum,tick_sum] at he
  have hl := he.trans (mul_le_mul_of_nonneg_left h.bound
    (by positivity : 0 ≤ 12 * (b:ℝ)))
  rw [mul_one] at hl
  have hu : 6 * (below F J (b*q)).card + 2 * (below F J (2*b*q)).card +
      (below F J (3*b*q)).card + 3 * (below F J (4*b*q)).card ≤ 12 * b := by
    exact_mod_cast hl
  by_contra! hn
  have h1 := hn b le_rfl (by omega)
  have h2 := hn (2*b) (by omega) (by omega)
  have h3 := hn (3*b) (by omega) (by omega)
  have h4 := hn (4*b) (by omega) le_rfl
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
