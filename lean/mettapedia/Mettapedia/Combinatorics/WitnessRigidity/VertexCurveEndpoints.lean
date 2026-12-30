import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveNearest

/-!
# The two endpoint cubes always include an optimum for a complemented downset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}


theorem Down.advantage (h : Down S G) (hr : R ⊆ S)
    (ht : 2 * (G ∩ R.powerset).card ≤ 2^R.card) :
    2 * G.card + (2^R.card - 2 * (G ∩ R.powerset).card) ≤ 2^S.card := by
  let d := 2^R.card - 2 * (G ∩ R.powerset).card
  have he : 2 * (G ∩ R.powerset).card + d = 2^R.card := by unfold d; omega
  have hc : 2 * G.card + d ≤
      2 * (2^(S \ R).card * (G ∩ R.powerset).card) + 2^(S \ R).card * d :=
    Nat.add_le_add (Nat.mul_le_mul_left 2 (h.density hr))
      (Nat.le_mul_of_pos_left _ (by positivity))
  rwa [← mul_left_comm,← Nat.mul_add,he,← pow_add,card_sdiff_add_card_eq_card hr] at hc

theorem Down.closest (h : Down S G) (hr : R ⊆ S) :
    alternative S (upper S G) ≤ distance (upper S G) R.powerset := by
  have hh := h.cost hr
  rcases le_or_gt (2 * (G ∩ R.powerset).card) (2^R.card) with ht|ht
  · have := h.advantage hr ht
    have := upper_size h
    have := h.full_cost
    exact (min_le_right _ _).trans (by omega)
  have := h.empty_cost
  exact (min_le_left _ _).trans (by omega)

theorem Down.exact_distance (h : Down S G) :
    alternative S (upper S G) + 1 = min (upper S G).card G.card := by
  have := h.empty_cost
  have := h.full_cost
  unfold alternative
  omega

theorem Down.dichotomy (h : Down S G) (hr : R ⊆ S) :
    min (upper S G).card G.card ≤ distance (upper S G) R.powerset + 1 := by
  rw [← h.exact_distance]
  exact Nat.succ_le_succ (h.closest hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
