import Mettapedia.Combinatorics.WitnessRigidity.LabelBudget

/-!
# Paying for a point only through the columns containing it
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

def share (q : ℕ) (S : Finset Y) := (q : ℝ) / S.card

theorem share_pos (q : ℕ) (S : Finset Y) : 0 ≤ share q S := by unfold share;positivity

theorem share_total [Fintype Y] (q : ℕ) (S : Finset Y) :
    (∑ y, if y ∈ S then share q S else 0) ≤ q := by
  rw [← sum_filter]
  have he : univ.filter (fun y => y ∈ S) = S := by ext; simp
  rw [he,sum_const,nsmul_eq_mul,share]
  rcases Nat.eq_zero_or_pos S.card with h|h
  · simp [h]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')]

def Light (F : K → Finset Y) (q : ℕ) (J : Finset K) :=
  (∑ k ∈ J, share q (F k)) < 1

theorem Light.sub (h : Light F q J) (hs : U ⊆ J) : Light F q U :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => share_pos _ _)).trans_lt h

theorem low_point [Fintype Y] (F : K → Finset Y) (J : Finset K)
    (hu : J.card * q < Fintype.card Y) :
    ∃ d : Y, Light F q (J.filter (fun j => d ∈ F j)) := by
  by_contra! h
  have hh (y : Y) : (1:ℝ) ≤ ∑ j ∈ J, if y ∈ F j then share q (F j) else 0 := by
    rw [← sum_filter]
    exact le_of_not_gt (h y)
  have he := sum_le_sum (s := univ) (fun y _ => hh y)
  rw [sum_comm (s := univ) (t := J),sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have hl := he.trans (sum_le_sum (s := J) (fun j _ => share_total q (F j)))
  rw [sum_const,nsmul_eq_mul] at hl
  exact (not_lt_of_ge hl) (by exact_mod_cast hu)

theorem Light.count (h : Light F q J) (hn : 0 < n)
    (hi : ∀ j ∈ J, 0 < (F j).card) (hl : ∀ j ∈ J, (F j).card ≤ n) :
    J.card * q < n := by
  have hh (j : K) (hj : j ∈ J) : (q : ℝ)/n ≤ share q (F j) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (hi j hj))
      (Nat.cast_le.mpr (hl j hj))
  have he := (sum_le_sum hh).trans_lt h
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr hn),one_mul] at he
  exact_mod_cast he

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
