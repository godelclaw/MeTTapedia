import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveSlices

/-!
# The full slice loses a point across the cut in a proper family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {x y a b : ℝ}


def Valid (S : Finset I) := ∀ F ⊆ S.powerset, F.card < 2^S.card →
  ∀ y, On S.card F.card y → ((interior S F).card : ℝ) ≤ y

theorem cube_cap (hf : F ⊆ S.powerset) : F.card ≤ 2^S.card :=
  (card_le_card hf).trans_eq (card_powerset _)

theorem has_bound (hf : F ⊆ S.powerset) : ∃ y, On S.card F.card y :=
  exists_on (by positivity) (by exact_mod_cast cube_cap hf)

theorem cut_bound (h : Valid S) (hf : F ⊆ S.powerset)
    (hfg : F.card + G.card < 2^(S.card+1)) (ha : On S.card F.card a)
    {L : Finset (Finset I)} (hl : L ⊆ interior S F ∩ G) :
    (L.card : ℝ) ≤ min a G.card := by
  have hc := card_le_card (hl.trans inter_subset_right)
  refine le_min ?_ (by exact_mod_cast hc)
  rcases (cube_cap hf).lt_or_eq with hh|hh
  · have := card_le_card (hl.trans inter_subset_left)
    exact le_trans (by exact_mod_cast this) (h F hf hh a ha)
  have he : (F.card : ℝ) = 2^S.card := by exact_mod_cast hh
  rw [he] at ha
  rw [ha.missing_one]
  rw [pow_succ] at hfg
  have hm : L.card + 1 ≤ 2^S.card := by omega
  exact le_sub_iff_add_le.mpr (by exact_mod_cast hm)

theorem Valid.step (h : Valid S) (hi : i ∉ S) : Valid (insert i S) := by
  intro F hf hc y hy
  rw [card_insert_of_notMem hi] at hc hy
  have hs := smaller hf
  have hh : (front F i).card + (back F i).card < 2^(S.card+1) :=
    (slice_sizes F i).trans_lt hc
  have hu : front F i ⊆ S.powerset := subset_union_left.trans hs
  have hv : back F i ⊆ S.powerset := subset_union_right.trans hs
  obtain ⟨a,ha⟩ := has_bound hu
  obtain ⟨b,hb⟩ := has_bound hv
  have hl := cut_bound h hu hh ha (lower_slice hi)
  have hr := cut_bound h hv ((add_comm _ _).trans_lt hh) hb (upper_slice hi)
  have hm := add_le_add hl hr
  rw [← Nat.cast_add,slice_sizes] at hm
  refine hm.trans (merge ha hb hy (by exact_mod_cast slice_sizes F i) (by positivity) ?_)
  exact le_sub_iff_add_le.mpr (by exact_mod_cast Nat.succ_le_of_lt hc)

theorem valid (S : Finset I) : Valid S := by
  induction S using Finset.induction_on with
  | empty =>
    intro F _ hc y hy
    rw [card_empty,pow_zero] at hc
    have hh := card_eq_zero.mp (show F.card = 0 by omega)
    subst F
    simp only [card_empty,Nat.cast_zero] at hy
    rw [← (origin 0).unique hy]
    simp [interior]
  | insert _ _ hi ih => exact ih.step hi

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
