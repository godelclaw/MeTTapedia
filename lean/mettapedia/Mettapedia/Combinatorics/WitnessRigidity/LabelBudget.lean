import Mettapedia.Combinatorics.WitnessRigidity.LabelSplit

/-!
# From one column to a simultaneous reserve of good deletions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L K : Type*} [Fintype Ω] {g : Ω → Y → L} {c : ℕ}

def DeletionBound (g : Ω → Y → L) (c : ℕ) :=
  ∀ S : Finset Y, (∑ w, failures g S w) ≤ c * Fintype.card Ω

theorem DeletionBound.mono (h : DeletionBound g c) {b : ℕ} (he : c ≤ b) :
    DeletionBound g b :=
  fun S => (h S).trans (Nat.mul_le_mul_right _ he)

variable [Fintype K] [Fintype L]

theorem DeletionBound.total (h : DeletionBound g c) (U : Finset Y) (F : K → Finset Y) :
    (∑ w, ∑ d ∈ U, tick (¬ Complete (g w) F d)) ≤
      Fintype.card Ω * ∑ k, min c (F k).card := by
  apply le_trans (sum_le_sum (s := univ) (fun w _ => incomplete_le g U F w))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rcases le_total c (F k).card with hl|hl
  · rw [min_eq_left hl,mul_comm]
    exact h _
  rw [min_eq_right hl]
  exact (sum_le_sum (s := univ) (fun w _ => failures_le g (F k) w)).trans_eq (by simp)

theorem DeletionBound.coarse (h : DeletionBound g c) (U : Finset Y) (F : K → Finset Y) :
    (∑ w, ∑ d ∈ U, tick (¬ Complete (g w) F d)) ≤
      Fintype.card Ω * (Fintype.card K * c) := by
  apply (h.total U F).trans
  apply Nat.mul_le_mul_left
  exact (sum_le_sum (s := univ) (fun k _ => min_le_left c (F k).card)).trans_eq (by simp)

theorem DeletionBound.loss [Fintype Y] (h : DeletionBound g c) (F : K → Finset Y) :
    (∑ p : Ω × Y, tick (¬ Complete (g p.1) F p.2)) ≤
      Fintype.card Ω * (Fintype.card K * c) := by
  rw [Fintype.sum_prod_type]
  exact h.coarse univ F

theorem DeletionBound.reserve [Nonempty Ω] (h : DeletionBound g c)
    (U : Finset Y) (F : K → Finset Y) :
    ∃ w, U.card ≤ (U.filter (Complete (g w) F)).card + ∑ k, min c (F k).card := by
  obtain ⟨w,hw⟩ : ∃ w, (∑ d ∈ U, tick (¬ Complete (g w) F d)) ≤
      ∑ k, min c (F k).card := by
    by_contra! hbad
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun w _ => hbad w)
    simp only [sum_const,card_univ,smul_eq_mul] at hh
    exact (not_lt_of_ge (h.total U F)) hh
  rw [tick_sum] at hw
  refine ⟨w,?_⟩
  have := card_filter_add_card_filter_not (s := U) (Complete (g w) F)
  omega

theorem DeletionBound.exists_complete [Fintype Y] [Nonempty Ω] (h : DeletionBound g c)
    (F : K → Finset Y) (hu : Fintype.card K * c < Fintype.card Y) :
    ∃ w d, Complete (g w) F d := by
  by_contra! hn
  have he := h.coarse univ F
  simp only [tick_true (hn _ _),sum_const,card_univ,smul_eq_mul,mul_one] at he
  exact (not_lt_of_ge he) (Nat.mul_lt_mul_of_pos_left hu Fintype.card_pos)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
