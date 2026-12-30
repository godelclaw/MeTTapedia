import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveZeros

/-!
# A product description of the full-rank family at every reference
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


theorem ones_hit (hz : E ⊆ Z) (he : E ⊆ S) (hi : i ∈ E)
    (hn : i ∉ mandatory S G) : i ∈ hits (shift Z (upper S G)) E := by
  have hd : S.erase i ∈ upper S G := mem_insert_of_mem (mem_sdiff.mpr
    ⟨mem_powerset.mpr (erase_subset _ _),fun h => hn (mem_filter.mpr ⟨he hi,h⟩)⟩)
  refine hit.mpr ⟨_,mem_image_of_mem (· ∆ Z) hd,?_⟩
  ext j
  simp only [mem_inter,mem_symmDiff,mem_erase,mem_singleton]
  grind

theorem ones_stopped (he : E ∈ stopped S (shift Z (upper S G))) (hz : E ⊆ Z) :
    E ⊆ mandatory S G ∧ 1 < E.card := by
  obtain ⟨hne,hs,hh⟩ := mem_stopped.mp he
  refine ⟨fun i hi => by_contra fun hn => notMem_empty _ (hh ▸ ones_hit hz hs hi hn),?_⟩
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  by_contra hn
  obtain ⟨i,hi⟩ := card_eq_one.mp (show E.card = 1 by omega)
  refine notMem_empty i (hh ▸ hit.mpr ⟨Z,mem_shift.mpr ?_,?_⟩)
  · rw [symmDiff_eq_empty.mpr rfl]
    exact mem_insert_self _ _
  rw [inter_eq_left.mpr hz,hi]

theorem Down.at_reference (h : Down S G) (hz : Z ⊆ S) :
    Y ∈ peelable S (shift Z (upper S G)) ↔
      Y ⊆ S ∧ Y \ Z ∈ peelable S (upper S G) ∧ (Y ∩ Z ∩ mandatory S G).card ≤ 1 := by
  refine ⟨fun hy => ⟨(mem_inside.mp hy).1,zeros_in hy,h.pair_bound hy⟩,?_⟩
  rintro ⟨hy,ha,hb⟩
  refine mem_inside.mpr ⟨hy,fun E he ht => ?_⟩
  by_cases hu : E ⊆ Z
  · obtain ⟨hm,hc⟩ := ones_stopped he hu
    exact hc.not_ge ((card_le_card (subset_inter (subset_inter ht hu) hm)).trans hb)
  obtain ⟨_,hs,hh⟩ := mem_stopped.mp he
  refine (mem_inside.mp ha).2 (E \ Z) (mem_stopped.mpr
    ⟨mt sdiff_eq_empty_iff_subset.mp hu,sdiff_subset.trans hs,
     eq_empty_iff_forall_notMem.mpr ?_⟩) (sdiff_subset_sdiff ht (Subset.refl _))
  exact fun i hi => notMem_empty i (hh ▸ h.zeros_hit hz hs hi)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
