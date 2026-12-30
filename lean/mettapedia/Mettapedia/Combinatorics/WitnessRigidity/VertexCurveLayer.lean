import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveTraces

/-!
# Bounding the overlap of opposite balls by one middle layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}


theorem projection_layer (hr : R ⊆ T) (ht : T.card = 2*l) :
    initial R (l+1) ∩ cap R l ⊆ restrictTo R (T.powersetCard l) := by
  intro D hd
  obtain ⟨hl,hu⟩ := mem_inter.mp hd
  obtain ⟨hs,hc⟩ := mem_initial.mp hl
  have hh := (mem_cap.mp hu).2
  rw [card_sdiff_of_subset hs] at hh
  have ha := card_le_card hs
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq
    (show l-D.card ≤ (T \ R).card by rw [card_sdiff_of_subset hr]; omega)
  have hv : Disjoint W D := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp (hw hi)).2 (hs hj)
  refine mem_image.mpr ⟨W ∪ D,mem_powersetCard.mpr
    ⟨union_subset (hw.trans sdiff_subset) (hs.trans hr),?_⟩,(assemble hw hs).1⟩
  rw [card_union_of_disjoint hv,he]
  omega

theorem two_balls (R : Finset I) (l : ℕ) :
    2 * binomialSum R.card (l+1) ≤ 2^R.card + (initial R (l+1) ∩ cap R l).card := by
  have hh := card_inter_add_card_union (initial R (l+1)) (cap R l)
  have hs : initial R (l+1) ∪ cap R l ⊆ R.powerset :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hu := card_le_card hs
  rw [card_powerset] at hu
  rw [initial_size,cap_size] at hh
  omega

theorem sparse_large (hr : 2*l < R.card) :
    2 * binomialSum R.card (l+1) ≤ 2^R.card := by
  have hh := two_balls R l
  have he : initial R (l+1) ∩ cap R l = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun D hd => ?_
    obtain ⟨hl,hu⟩ := mem_inter.mp hd
    obtain ⟨hs,hc⟩ := mem_initial.mp hl
    have hh := (mem_cap.mp hu).2
    rw [card_sdiff_of_subset hs] at hh
    omega
  simpa only [he,card_empty,add_zero] using hh

theorem sparse_bound (hr : R ⊆ S) (hl : 2*l ≤ S.card) :
    2 * binomialSum R.card (l+1) ≤ 2^R.card + (2*l).choose l := by
  rcases le_or_gt R.card (2*l) with h|h
  · obtain ⟨T,ht,_,hc⟩ := exists_subsuperset_card_eq hr h hl
    have hh := (card_le_card (projection_layer ht hc)).trans card_image_le
    rw [card_powersetCard,hc] at hh
    exact (two_balls _ _).trans (Nat.add_le_add_left hh _)
  exact (sparse_large h).trans (Nat.le_add_right _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
