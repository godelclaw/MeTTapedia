import Mettapedia.Combinatorics.WitnessRigidity.LabelPost

/-!
# A constant size cutoff with room to delete all earlier representatives
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

def below (F : K → Finset Y) (J : Finset K) (m : ℕ) :=
  J.filter (fun j => (F j).card ≤ m)

theorem charge_tiers {s b : ℕ} (hs : 0 < s) :
    (↑(2 * tick (s ≤ b*q) + 1 * tick (s ≤ 2*b*q) + tick (s ≤ 4*b*q)) : ℝ) ≤
      4 * (b:ℝ) * (q/s : ℝ) := by
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hs)]
  norm_cast
  by_cases h : s ≤ b*q
  · have hh : s ≤ 2*b*q := by nlinarith
    have hu : s ≤ 4*b*q := by nlinarith
    rw [tick_true h,tick_true hh,tick_true hu]
    nlinarith
  rw [tick_false h]
  by_cases hh : s ≤ 2*b*q
  · have hu : s ≤ 4*b*q := by nlinarith
    rw [tick_true hh,tick_true hu]
    nlinarith
  rw [tick_false hh]
  by_cases hu : s ≤ 4*b*q <;> simp [hu]

theorem Light.cutoff (h : Light F q J) (hi : ∀ j ∈ J, 0 < (F j).card)
    {b : ℕ} (hb : 0 < b) :
    ∃ t, b ≤ t ∧ t ≤ 4*b ∧ 2 * (below F J (t*q)).card < t := by
  have he := sum_le_sum (s := J) (fun j hj => charge_tiers (b := b) (q := q) (hi j hj))
  rw [← mul_sum,← Nat.cast_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    tick_sum,tick_sum,tick_sum] at he
  have hl := he.trans_lt (mul_lt_mul_of_pos_left h
    (by positivity : 0 < 4 * (b:ℝ)))
  rw [mul_one] at hl
  have hu : 2 * (below F J (b*q)).card + 1 * (below F J (2*b*q)).card +
      (below F J (4*b*q)).card < 4 * b := by exact_mod_cast hl
  by_contra! hn
  have h1 := hn b le_rfl (by omega)
  have h2 := hn (2*b) (by omega) (by omega)
  have h3 := hn (4*b) (by omega) le_rfl
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
