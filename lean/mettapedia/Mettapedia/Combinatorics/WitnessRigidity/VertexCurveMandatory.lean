import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveOptimize

/-!
# Which coordinates can be fitted without changing a prescribed one?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


/-- The sites lying in every nonzero word of the complemented downset. -/
def mandatory (S : Finset I) (G : Finset (Finset I)) := S.filter fun i => S.erase i ∈ G

theorem Down.must (h : Down S G) (hd : D ∈ upper S G) (hne : D ≠ ∅) :
    mandatory S G ⊆ D := by
  intro i hi
  by_contra hn
  obtain ⟨hs,hg⟩ := mem_sdiff.mp ((mem_insert.mp hd).resolve_left hne)
  exact hg (h.mono (mem_filter.mp hi).2 fun j hj => mem_erase.mpr
    ⟨fun h => hn (h ▸ hj),mem_powerset.mp hs hj⟩)

theorem Down.mandatory_iff (h : Down S G) (hi : i ∈ S) :
    i ∈ mandatory S G ↔ ∀ D ∈ S.powerset, D ∉ G → i ∈ D := by
  refine ⟨fun hm D hd hn => ?_,fun hh => mem_filter.mpr ⟨hi,?_⟩⟩
  · exact h.must (mem_insert_of_mem (mem_sdiff.mpr ⟨hd,hn⟩))
      (fun he => hn (he.symm ▸ h.zero)) hm
  by_contra hn
  exact notMem_erase i _ (hh _ (mem_powerset.mpr (erase_subset _ _)) hn)

theorem Down.pair_bound (h : Down S G) (hy : Y ∈ peelable S (shift Z (upper S G))) :
    (Y ∩ Z ∩ mandatory S G).card ≤ 1 := by
  let T := Y ∩ Z ∩ mandatory S G
  have ht : T ⊆ Y := inter_subset_left.trans inter_subset_left
  have hz : T ⊆ Z := inter_subset_left.trans inter_subset_right
  have hu : T ⊆ mandatory S G := inter_subset_right
  by_contra hn
  have hc : T ≠ ∅ := by intro he; change ¬ T.card ≤ 1 at hn; simp [he] at hn
  obtain ⟨hs,hi⟩ := mem_inside.mp hy
  refine hi T (mem_stopped.mpr ⟨hc,ht.trans hs,eq_empty_iff_forall_notMem.mpr ?_⟩) ht
  intro i hi
  obtain ⟨D,hd,he⟩ := hit.mp hi
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hd
  by_cases hn' : W = ∅
  · rw [hn',show (∅ : Finset I) ∆ Z = Z by ext; simp [mem_symmDiff],
      inter_eq_left.mpr hz] at he
    exact hn (le_of_eq (card_eq_one.mpr ⟨_,he⟩))
  obtain ⟨ht',hD⟩ := mem_inter.mp (he.symm ▸ mem_singleton_self _ : i ∈ T ∩ (W ∆ Z))
  have := h.must hw hn' (hu ht')
  have := hz ht'
  simp only [mem_symmDiff] at hD
  tauto

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
