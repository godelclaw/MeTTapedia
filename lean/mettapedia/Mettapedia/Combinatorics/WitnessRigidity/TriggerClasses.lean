import Mettapedia.Combinatorics.WitnessRigidity.TriggerPeelSpan

/-!
# The generators of each closed set partition the cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def generators (F : Finset (Finset I)) (J : Finset I) := J.powerset.filter (fun Y => Spans F Y J)

theorem mem_generators : Y ∈ generators F J ↔ Y ⊆ J ∧ Spans F Y J := by
  rw [generators,mem_filter,mem_powerset]

theorem fixed_span (hf : F ⊆ S.powerset) (hy : Y ⊆ S) :
    ∃ J ∈ stableSets S F, Y ∈ generators F J := by
  have hh : ((stableSets S F).filter (Y ⊆ ·)).Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_stable.mpr ⟨Subset.refl _,fixed_support hf⟩,hy⟩⟩
  obtain ⟨J,hj,hmin⟩ := exists_min_image _ card hh
  obtain ⟨hj,hu⟩ := mem_filter.mp hj
  refine ⟨J,hj,mem_generators.mpr ⟨hu,fun K hk ht => ?_⟩⟩
  obtain ⟨hs,hj⟩ := mem_stable.mp hj
  have hc := hmin (J ∩ K) (mem_filter.mpr ⟨mem_stable.mpr
    ⟨inter_subset_left.trans hs,hj.inter hk⟩,subset_inter hu ht⟩)
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hc)

theorem partition_size (hf : F ⊆ S.powerset) :
    ∑ J ∈ stableSets S F, (generators F J).card = 2^S.card := by
  have hd : (stableSets S F : Set (Finset I)).PairwiseDisjoint (generators F) := by
    intro J hj X hx hn
    refine disjoint_left.mpr fun Y ha hb => ?_
    obtain ⟨h₁,h₂⟩ := mem_generators.mp ha
    obtain ⟨h₃,h₄⟩ := mem_generators.mp hb
    exact hn ((mem_stable.mp hj).2.ext (mem_stable.mp hx).2 h₁ h₃ h₂ h₄)
  have he : (stableSets S F).biUnion (generators F) = S.powerset := by
    ext Y
    rw [mem_biUnion,mem_powerset]
    refine ⟨?_,fixed_span hf⟩
    rintro ⟨J,hj,hy⟩
    exact (mem_generators.mp hy).1.trans (mem_stable.mp hj).1
  rw [← card_biUnion hd,he,card_powerset]

theorem relative_complement (hy : Y ⊆ J) : J \ (J \ Y) = Y := by
  ext i
  simp only [mem_sdiff]
  grind

theorem generator_card (hj : Fixed F J) :
    (generators F J).card = (peelable J (induces F J)).card := by
  have hh : peelable J (induces F J) = (generators F J).image (J \ ·) := by
    ext Y
    rw [peel_iff (induced_in _ _),local_span hj sdiff_subset,mem_image]
    constructor
    · rintro ⟨hy,hs⟩
      exact ⟨_,mem_generators.mpr ⟨sdiff_subset,hs⟩,relative_complement hy⟩
    rintro ⟨D,hd,rfl⟩
    obtain ⟨hd,hs⟩ := mem_generators.mp hd
    exact ⟨sdiff_subset,by rwa [relative_complement hd]⟩
  rw [hh]
  refine Eq.symm (card_image_iff.mpr fun D hd B hb h => ?_)
  exact (relative_complement (mem_generators.mp hd).1).symm.trans
    ((congrArg (J \ ·) h).trans (relative_complement (mem_generators.mp hb).1))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
