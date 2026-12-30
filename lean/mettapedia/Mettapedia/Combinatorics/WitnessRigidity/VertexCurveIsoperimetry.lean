import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveMedian

/-!
# A linear lower bound from the median boundary of the Boolean cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


theorem at_half (n : ℕ) : On n (2^n/2) (2^n/2 - midpoint n) := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n = 2*k by omega,← mass_even k,← even_height k,sub_sub_cancel]
    exact on_segment (by omega) (by norm_num) (by norm_num)
  rw [hk,← mass_odd k,← odd_height k,sub_sub_cancel]
  exact on_segment (by omega) zero_le_one le_rfl

theorem On.median_bound (h : On n x y) (hl : 0 ≤ x) (hu : x ≤ 2^n) :
    midpoint n * min x (2^n - x) ≤ 2^n/2 * (x-y) := by
  rcases le_total x (2^n/2) with hh|hh
  · rw [min_eq_left (by linarith)]
    linarith only [h.chord (origin n) (at_half n) hl hh]
  rw [min_eq_right (by linarith)]
  linarith only [hh,h.chord (at_half n) (top n) hh hu]

variable {I : Type} {S : Finset I} {F : Finset (Finset I)}

/-- The bound holds even if the family is neither hereditary nor connected. -/
theorem isoperimetry (hf : F ⊆ S.powerset) :
    midpoint S.card * min (F.card : ℝ) (2^S.card - F.card) ≤
      2^S.card/2 * ((rim S F).card : ℝ) := by
  rcases (cube_cap hf).lt_or_eq with hc|hc
  · obtain ⟨y,hy⟩ := has_bound hf
    exact (hy.median_bound (by positivity) (by exact_mod_cast cube_cap hf)).trans
      (mul_le_mul_of_nonneg_left (boundary hf hc hy) (by positivity))
  rw [show (F.card : ℝ) = 2^S.card by exact_mod_cast hc,sub_self,
    min_eq_right (by positivity),mul_zero]
  positivity

theorem isoperimetry_nat (hf : F ⊆ S.powerset) :
    (S.card+1) * S.card.choose (S.card/2) * min F.card (2^S.card-F.card) ≤
      (S.card/2+1) * 2^S.card * (rim S F).card := by
  have he := isoperimetry hf
  rw [midpoint,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he
  have h : ((S.card:ℝ)+1) * (S.card.choose (S.card/2):ℝ) *
      min (F.card : ℝ) (2^S.card - F.card) ≤
      (((S.card/2 : ℕ):ℝ) + 1) * 2^S.card * (rim S F).card := by
    linarith only [he]
  rw [show (2:ℝ)^S.card - F.card = ((2^S.card - F.card : ℕ) : ℝ) by
    rw [Nat.cast_sub (cube_cap hf)]; push_cast; rfl,← Nat.cast_min] at h
  exact_mod_cast h

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
