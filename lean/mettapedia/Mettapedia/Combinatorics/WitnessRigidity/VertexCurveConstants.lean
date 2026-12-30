import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveApproximate

/-!
# Explicit stability constants for every finite number of sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}


def rate (n k : ℕ) : ℝ := max (2^(k+1)) (1 + radius n * (1 + 1/(k:ℝ)))

theorem rate_one (n k : ℕ) : 1 ≤ rate n k :=
  le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (le_max_left _ _)

theorem long_edges (hf : F ⊆ S.powerset) (hk : 0 < k)
    (hg : ∀ E ∈ stopped S F, k < E.card) :
    ((rim S (peelable S F)).card : ℝ) ≤ (1 + 1/(k:ℝ)) * excess S F := by
  have hh := rim_weighted hf (k := k+1) hg
  rw [Nat.add_sub_cancel,slack_eq hf] at hh
  have hv : (k : ℝ) * (rim S (peelable S F)).card ≤ ((k:ℝ)+1) * excess S F :=
    by exact_mod_cast hh
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
  exact hv

theorem finite_stability (hf : F ⊆ S.powerset) (hu : Uses F S) (hk : 0 < k) :
    (alternative S F : ℝ) ≤ rate S.card k * excess S F := by
  by_cases hg : ∀ E ∈ stopped S F, k < E.card
  · have hh := mul_le_mul_of_nonneg_left (long_edges hf hk hg) (radius_pos S.card).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right (2^((k:ℕ)+1) : ℝ) _) (Nat.cast_nonneg _))
    linarith only [near_boundary hf hu,hh]
  push Not at hg
  obtain ⟨E,he,hcard⟩ := hg
  have hh := (alternative_empty hf hu).trans (short_edge hf hu he hcard)
  rw [slack_eq hf] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_left (2^((k:ℕ)+1) : ℝ) _) (Nat.cast_nonneg _))
  exact_mod_cast hh

theorem full_rank_stability (hf : F ⊆ S.powerset) (hk : 0 < k) :
    ∃ R ⊆ S, (distance F R.powerset : ℝ) ≤
      rate (footprint F).card k * excess S F := by
  obtain ⟨R,hr,he⟩ := alternative_cube (footprint F) F
  refine ⟨R,hr.trans (footprint_in hf),?_⟩
  rw [he,excess,peel_on_support hf]
  exact finite_stability (in_footprint _) (uses_footprint _) hk

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
