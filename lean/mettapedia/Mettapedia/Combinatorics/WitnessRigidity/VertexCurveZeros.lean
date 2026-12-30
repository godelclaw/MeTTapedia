import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveMandatory

/-!
# Traces on the zero sites of a reference word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


theorem zeros_in (hy : Y ∈ peelable S (shift Z F)) : Y \ Z ∈ peelable S F := by
  obtain ⟨hs,hi⟩ := mem_inside.mp hy
  refine mem_inside.mpr ⟨sdiff_subset.trans hs,fun E he ht => ?_⟩
  obtain ⟨hn,hs,hh⟩ := mem_stopped.mp he
  refine hi E (mem_stopped.mpr ⟨hn,hs,eq_empty_iff_forall_notMem.mpr ?_⟩)
    (ht.trans sdiff_subset)
  intro i hi
  obtain ⟨D,hd,hu⟩ := hit.mp hi
  obtain ⟨T,ht',rfl⟩ := mem_image.mp hd
  refine notMem_empty i (hh ▸ hit.mpr ⟨T,ht',?_⟩)
  rw [← hu]
  ext j
  simp only [mem_inter,mem_symmDiff]
  have := fun h => (mem_sdiff.mp (ht h : j ∈ Y \ Z)).2
  tauto

theorem Down.zeros_hit (h : Down S G) (hz : Z ⊆ S) (he : E ⊆ S)
    (hi : i ∈ hits (upper S G) (E \ Z)) :
    i ∈ hits (shift Z (upper S G)) E := by
  obtain ⟨D,hd,hi'⟩ := hit.mp hi
  obtain ⟨hi,hid⟩ := mem_inter.mp (hi'.symm ▸ mem_singleton_self _ : i ∈ (E \ Z) ∩ D)
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  refine shifted_hit (S := S) hi (mem_insert_of_mem (mem_sdiff.mpr ⟨?_,?_⟩))
  · exact mem_powerset.mpr (union_subset sdiff_subset (symmDiff_subset_union.trans
      (union_subset hz (singleton_subset_iff.mpr (he hi)))))
  intro hg
  have hh := (mem_sdiff.mp ((mem_insert.mp hd).resolve_left
    (fun hh => notMem_empty _ (hh ▸ hid)))).2
  apply hh
  apply h.mono hg
  intro j hj
  have hs := mem_powerset.mp (upper_in _ _ hd) hj
  have he' : j ∈ E → j ∉ Z → j = i := fun ha hb =>
    mem_singleton.mp (hi' ▸ mem_inter.mpr ⟨mem_sdiff.mpr ⟨ha,hb⟩,hj⟩)
  simp only [mem_union,mem_sdiff,mem_symmDiff,mem_singleton]
  grind

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
