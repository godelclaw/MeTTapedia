import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveSmallEdge

/-!
# Two candidate cubes suffice for the stability upper bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}


def radius (n : ℕ) : ℝ := (2^n/2) / midpoint n

def excess (S : Finset I) (F : Finset (Finset I)) := (peelable S F).card - F.card

def alternative (S : Finset I) (F : Finset (Finset I)) :=
  min (distance F (∅ : Finset I).powerset) (distance F S.powerset)

theorem radius_pos (n : ℕ) : 0 < radius n := div_pos (by positivity) (midpoint_pos _)

theorem slack_eq (hf : F ⊆ S.powerset) : slackAt F S = excess S F := by
  rw [slackAt,induces_all hf,excess]

theorem alternative_cube (S : Finset I) (F : Finset (Finset I)) :
    ∃ R ⊆ S, distance F R.powerset = alternative S F := by
  unfold alternative
  rcases le_total (distance F (∅ : Finset I).powerset) (distance F S.powerset) with h|h
  · exact ⟨_,empty_subset _,(min_eq_left h).symm⟩
  exact ⟨_,Subset.refl _,(min_eq_right h).symm⟩

theorem alternative_full (hf : F ⊆ S.powerset) :
    alternative S F ≤ 2^S.card - F.card := by
  refine le_trans (min_le_right _ _) ?_
  rw [distance,sdiff_eq_empty_iff_subset.mpr hf,card_empty,zero_add,
    card_sdiff_of_subset hf,card_powerset]

theorem alternative_empty (hf : F ⊆ S.powerset) (hu : Uses F S) :
    alternative S F ≤ (peelable S F).card := by
  rcases (peel_bound hf).lt_or_eq with hh|hh
  · refine le_trans (min_le_left _ _) ?_
    have he := Nat.add_le_add (card_le_card (sdiff_subset (s := F) (t := (∅ : Finset I).powerset)))
      (card_le_card (sdiff_subset (s := (∅ : Finset I).powerset) (t := F)))
    simp only [card_powerset,card_empty,pow_zero] at he
    exact he.trans hh
  have he := alternative_full hf
  have hc := congrArg card (peel_full hf hu hh.symm)
  rw [card_powerset] at hc
  omega

theorem near_boundary (hf : F ⊆ S.powerset) (hu : Uses F S) :
    (alternative S F : ℝ) ≤ excess S F +
      radius S.card * ((rim S (peelable S F)).card : ℝ) := by
  have hh := isoperimetry (S := S) (F := peelable S F) (inside_in _ _)
  have hc := cube_cap (S := S) (F := peelable S F) (inside_in _ _)
  have ha : alternative S F ≤ excess S F +
      min (peelable S F).card (2^S.card - (peelable S F).card) := by
    have := alternative_full hf
    have := alternative_empty hf hu
    unfold excess
    omega
  have he : (alternative S F : ℝ) ≤ (excess S F : ℝ) +
      min ((peelable S F).card : ℝ) (2^S.card - (peelable S F).card) := by
    rw [show (2:ℝ)^S.card - (peelable S F).card =
      ((2^S.card - (peelable S F).card : ℕ) : ℝ) by rw [Nat.cast_sub hc]; push_cast; rfl,
      ← Nat.cast_min]
    exact_mod_cast ha
  refine he.trans (add_le_add_right ?_ _)
  rw [radius,div_mul_eq_mul_div,le_div_iff₀ (midpoint_pos _),mul_comm]
  exact hh

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
