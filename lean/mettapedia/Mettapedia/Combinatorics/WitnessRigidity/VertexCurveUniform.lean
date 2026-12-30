import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveRoot

/-!
# Stability with an explicit constant depending only on the prohibited sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped Real
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}


def budget (n k : ℕ) := max (2^(k+1)) (1 + allowance n * (1 + 1/(k:ℝ)))

theorem budget_one (n k : ℕ) : 1 ≤ budget n k :=
  le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (le_max_left _ _)

theorem rate_le {s : ℕ} (h : s ≤ n) (k : ℕ) : rate s k ≤ budget n k :=
  max_le_max le_rfl (add_le_add_right
    (mul_le_mul_of_nonneg_right (radius_upper h) (by positivity)) _)

theorem excess_bound (hf : F ⊆ S.powerset) (hk : 0 < k) :
    ∃ R ⊆ S, (distance F R.powerset : ℝ) ≤ budget S.card k * excess S F := by
  obtain ⟨R,hr,he⟩ := full_rank_stability hf hk
  exact ⟨R,hr,he.trans (mul_le_mul_of_nonneg_right
    (rate_le (card_le_card (footprint_in hf)) k) (Nat.cast_nonneg _))⟩

theorem silent_bound (hf : F ⊆ S.powerset) (hk : 0 < k) :
    ∃ R ⊆ S, (distance F R.powerset : ℝ) ≤ budget S.card k * defect S F := by
  obtain ⟨R,hr,he⟩ := excess_bound hf hk
  have hc : excess S F ≤ defect S F := by
    have := top_slack hf
    unfold excess
    omega
  exact ⟨R,hr,he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc)
    (zero_le_one.trans (budget_one _ _)))⟩

variable [Fintype I] {H : Finset I → Prop}

theorem mixed_bound (hf : F ⊆ S.powerset) (h : P = prohibited S H)
    (hh : Antitone H) (he : H ∅) (hk : 0 < k) :
    ∃ R, Supports S H R ∧
      (distance F R.powerset : ℝ) ≤ budget P.card k * ((best S H - total S F H : ℕ) : ℝ) := by
  obtain ⟨R,hr,hd⟩ := silent_bound (restricted_in P F) hk
  have hp : P ⊆ S := h.symm ▸ prohibited_in _ _
  let c := budget P.card k
  let m := (2:ℝ)^(S \ P).card
  have ha := lift_cube hf hp hr
  have hb := mixed hf h hh he
  refine ⟨_,allowed_in h hr,?_⟩
  have hc := budget_one P.card k
  have ht : (0:ℝ) ≤ c := zero_le_one.trans hc
  have hh' : 0 ≤ m := by unfold m; positivity
  have hm : (distance F (R ∪ (S \ P)).powerset : ℝ) ≤
      (holes S P F).card + m * distance (restrictTo P F) R.powerset := by
    unfold m
    exact_mod_cast ha
  have hw : m * defect P (restrictTo P F) + (holes S P F).card ≤
      ((best S H - total S F H : ℕ) : ℝ) := by
    unfold m
    exact_mod_cast hb
  refine le_trans hm (le_trans ?_ (mul_le_mul_of_nonneg_left hw ht))
  unfold c at *
  linarith only [mul_le_mul_of_nonneg_left hd hh',
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (holes S P F).card)]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
