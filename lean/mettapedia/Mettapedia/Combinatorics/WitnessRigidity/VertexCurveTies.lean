import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveEndpoints

/-!
# All nontrivial optimal anchored cubes for complemented downsets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}


theorem Down.proper_tie (h : Down S G) (hr : R ⊆ S) (hne : R ≠ ∅) (hns : R ≠ S) :
    distance (upper S G) R.powerset = alternative S (upper S G) ↔
      2 * G.card = 2^S.card ∧ G = cylinder S R (G ∩ R.powerset) := by
  let m := 2^(S \ R).card
  let u := (G ∩ R.powerset).card
  have hh : m * 2^R.card = 2^S.card := by
    unfold m
    rw [← pow_add,card_sdiff_add_card_eq_card hr]
  have hm : 1 < m := one_lt_pow₀ (by decide)
    (fun hc => hns (Subset.antisymm hr (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hc))))
  have hc := h.cost hr
  have hd := h.exact_distance
  have hz := upper_size h
  have hs : G ⊆ cylinder S R (G ∩ R.powerset) := fun D hD =>
    mem_cylinder.mpr ⟨mem_powerset.mp (h.sub hD),mem_inter.mpr
      ⟨h.mono hD inter_subset_left,mem_powerset.mpr inter_subset_right⟩⟩
  have hw : (cylinder S R (G ∩ R.powerset)).card = m*u :=
    cylinder_size hr inter_subset_right
  change _ = _ + 2 * u at hc
  constructor
  · intro ht
    have hu : 2 * u ≤ 2^R.card := by
      obtain ⟨r,he⟩ := Nat.exists_eq_succ_of_ne_zero (show R.card ≠ 0 by
        exact fun h => hne (card_eq_zero.mp h))
      rw [he,pow_succ] at hc ⊢
      omega
    have hy : 2*u = 2^R.card := by
      by_contra hn
      have hl := Nat.mul_lt_mul_of_pos_right hm (show 0 < 2^R.card - 2*u by omega)
      rw [one_mul,Nat.mul_sub,hh,mul_left_comm m] at hl
      have hb := card_le_card hs
      omega
    rw [← hy,mul_left_comm] at hh
    exact ⟨by omega,eq_of_subset_of_card_le hs (by omega)⟩
  rintro ⟨he,hg⟩
  have hh' : m * (2*u) = m * 2^R.card := by
    rw [mul_left_comm,← hw,← hg,he,hh]
  have := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) hh'
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
