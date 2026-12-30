import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveCenter

/-!
# Changing the reference can only enlarge the peeling family of an upper set with zero
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


theorem shifted_hit (hj : j ∈ E)
    (hu : (S \ E) ∪ (Z ∆ {j}) ∈ F) : j ∈ hits (shift Z F) E := by
  refine hit.mpr ⟨_,mem_image_of_mem (· ∆ Z) hu,?_⟩
  ext i
  simp only [mem_inter,mem_symmDiff,mem_union,mem_sdiff,mem_singleton]
  grind

theorem Down.keep_hit (h : Down S G) (hz : Z ⊆ S) (he : E ⊆ S)
    (hi : i ∈ hits (upper S G) E) :
    (hits (shift Z (upper S G)) E).Nonempty := by
  obtain ⟨D,hd,hi'⟩ := hit.mp hi
  obtain ⟨hi,hid⟩ := mem_inter.mp (hi'.symm ▸ mem_singleton_self _ : i ∈ E ∩ D)
  have he' (j : I) (hj : j ∈ E) (hw : i ∈ Z ∆ {j}) :
      (hits (shift Z (upper S G)) E).Nonempty := by
    refine ⟨j,shifted_hit (S := S) hj (mem_insert_of_mem (mem_sdiff.mpr ⟨?_,?_⟩))⟩
    · exact mem_powerset.mpr (union_subset sdiff_subset (symmDiff_subset_union.trans
        (union_subset hz (singleton_subset_iff.mpr (he hj)))))
    intro hm
    have hn := (mem_sdiff.mp ((mem_insert.mp hd).resolve_left
      (fun hh => notMem_empty _ (hh ▸ hid)))).2
    apply hn
    apply h.mono hm
    intro k hk
    by_cases hm : k ∈ E
    · have hki := mem_singleton.mp (hi' ▸ mem_inter.mpr ⟨hm,hk⟩)
      exact mem_union_right _ (hki.symm ▸ hw)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powerset.mp (upper_in _ _ hd) hk,hm⟩)
  by_cases hm : i ∈ Z
  · by_cases ht : ∃ j ∈ E, j ≠ i
    · obtain ⟨j,hj,hne⟩ := ht
      exact he' j hj (mem_symmDiff.mpr (.inl ⟨hm,by simp [Ne.symm hne]⟩))
    push Not at ht
    have hh : E = {i} := by ext; simp only [mem_singleton]; grind
    refine ⟨i,hit.mpr ⟨Z,mem_shift.mpr ?_,?_⟩⟩
    · rw [symmDiff_eq_empty.mpr rfl]
      exact mem_insert_self _ _
    rw [hh,inter_eq_left.mpr (singleton_subset_iff.mpr hm)]
  exact he' i hi (mem_symmDiff.mpr (.inr ⟨mem_singleton_self _,hm⟩))

theorem Down.minimum (h : Down S G) (hz : Z ⊆ S) :
    peelable S (upper S G) ⊆ peelable S (shift Z (upper S G)) := by
  intro Y hy
  obtain ⟨hs,hi⟩ := mem_inside.mp hy
  refine mem_inside.mpr ⟨hs,fun E he ht => ?_⟩
  obtain ⟨hne,he,h₀⟩ := mem_stopped.mp he
  refine hi E (mem_stopped.mpr ⟨hne,he,eq_empty_iff_forall_notMem.mpr fun i hh => ?_⟩) ht
  exact (h.keep_hit hz he hh).ne_empty h₀

theorem Down.all_centers (h : Down S G) (hz : Z ⊆ S) :
    excess S (upper S G) ≤ excess S (shift Z (upper S G)) ∧
    defect S (upper S G) ≤ defect S (shift Z (upper S G)) := by
  have hh := card_le_card (h.minimum hz)
  have := top_slack (shift_sub (upper_in S G) hz)
  rw [h.attains]
  unfold excess
  rw [shift_size] at *
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
