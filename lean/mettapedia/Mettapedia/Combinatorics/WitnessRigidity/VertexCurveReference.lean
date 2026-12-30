import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveOnes

/-!
# Exact full-rank counts for thresholds at arbitrary reference words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


theorem Down.criterion (h : Down S G) :
    Y ∈ peelable S (upper S G) ↔ Y ⊆ S ∧ S \ Y ∉ interior S G := by
  rw [peel_iff (upper_in _ _)]
  apply and_congr_right
  intro _
  constructor
  · intro hs hm
    have hh := hs _ (h.mem_fixed hm) (Subset.refl _)
    exact h.top (h.mono (mem_interior.mp hm).1 hh)
  intro hn K hk hu
  by_contra ht
  have hh := h.fixed_mem (J := S ∩ K) inter_subset_left
    (fun he => ht (inter_eq_left.mp he)) ((fixed_support (upper_in _ _)).inter hk)
  obtain ⟨hg,ha⟩ := mem_interior.mp hh
  have he := subset_inter (sdiff_subset (s := S) (t := Y)) hu
  apply hn
  exact mem_interior.mpr ⟨h.mono hg he,fun j hj =>
    ⟨h.mono (ha j hj).1 (insert_subset_insert j he),h.mono (ha j hj).2
      (erase_subset_erase j he)⟩⟩

theorem peel_tail (hk : k < S.card) :
    Y ∈ peelable S (tailFamily S k) ↔ Y ⊆ S ∧ Y.card ≤ S.card-k := by
  rw [tailFamily,(down_ball hk).criterion,interior_ball hk,mem_initial]
  apply and_congr_right
  intro hy
  rw [card_sdiff_of_subset hy,and_iff_right sdiff_subset]
  have := card_le_card hy
  omega

theorem free_tail (hk : k+1 < S.card) : mandatory S (initial S (k+1)) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨hi,hm⟩ := mem_filter.mp hi
  have hh := (mem_initial.mp hm).2
  rw [card_erase_of_mem hi] at hh
  omega

theorem centered_tail (hk : k+1 < S.card) (hz : Z ⊆ S) :
    Y ∈ peelable S (shift Z (tailFamily S k)) ↔ Y ⊆ S ∧ (Y \ Z).card ≤ S.card-k := by
  have hh : k < S.card := by omega
  rw [tailFamily,(down_ball hh).at_reference hz,free_tail hk]
  apply and_congr_right
  intro hy
  rw [← tailFamily,peel_tail hh]
  simp [sdiff_subset.trans hy]

theorem centered_count (hk : k+1 < S.card) (hz : Z ⊆ S) :
    (peelable S (shift Z (tailFamily S k))).card =
      2^Z.card * binomialSum (S \ Z).card (S.card-k+1) := by
  have he : peelable S (shift Z (tailFamily S k)) =
      cylinder S (S \ Z) (initial (S \ Z) (S.card-k+1)) := by
    ext Y
    rw [centered_tail hk hz,mem_cylinder,mem_initial,and_iff_right inter_subset_right]
    apply and_congr_right
    intro hy
    have hh : Y ∩ (S \ Z) = Y \ Z := by
      ext
      simp only [mem_inter,mem_sdiff]
      grind
    rw [hh]
    omega
  rw [he,cylinder_size (G := initial (S \ Z) (S.card-k+1)) sdiff_subset (filter_subset _ _),relative_complement hz,initial_size]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
