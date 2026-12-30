import Mettapedia.Combinatorics.WitnessRigidity.TriggerClasses

/-!
# Nonnegative local contributions to the zero-hit deficit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def slackAt (F : Finset (Finset I)) (J : Finset I) :=
  (peelable J (induces F J)).card - (induces F J).card

theorem silent_complement (hf : F ⊆ S.powerset) :
    silentSets S F = (stableSets S F).image (S \ ·) := by
  ext E
  rw [silentSets,mem_filter,mem_powerset,mem_image,← fixed_iff hf]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨_,mem_stable.mpr ⟨sdiff_subset,h⟩,relative_complement he⟩
  rintro ⟨J,hj,rfl⟩
  obtain ⟨hj,h⟩ := mem_stable.mp hj
  exact ⟨sdiff_subset,by rwa [relative_complement hj]⟩

theorem induce_complement (hf : F ⊆ S.powerset) (J : Finset I) :
    avoid F (S \ J) = induces F J := by
  ext D
  rw [mem_avoid,induces,mem_filter]
  apply and_congr_right
  intro hd
  constructor
  · intro h i hi
    by_contra hn
    exact disjoint_right.mp h hi (mem_sdiff.mpr ⟨mem_powerset.mp (hf hd) hi,hn⟩)
  exact fun h => disjoint_right.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (h hi)

theorem blind_count (hf : F ⊆ S.powerset) :
    blind S F = ∑ J ∈ stableSets S F, (induces F J).card := by
  rw [blind,silent_complement hf,sum_image]
  · exact sum_congr rfl fun _ _ => congrArg card (induce_complement hf _)
  exact fun _ ha _ hb h => (relative_complement (mem_stable.mp ha).1).symm.trans
    ((congrArg (S \ ·) h).trans (relative_complement (mem_stable.mp hb).1))

theorem closure_decomposition (hf : F ⊆ S.powerset) :
    defect S F = ∑ J ∈ stableSets S F, slackAt F J := by
  have he : (∑ J ∈ stableSets S F, slackAt F J) + blind S F = 2^S.card := by
    rw [blind_count hf,← sum_add_distrib,← partition_size hf]
    refine sum_congr rfl fun J hj => ?_
    rw [generator_card (mem_stable.mp hj).2,slackAt]
    exact Nat.sub_add_cancel (peel_bound (induced_in F J))
  unfold defect
  omega

theorem top_slack (hf : F ⊆ S.powerset) :
    (peelable S F).card ≤ F.card + defect S F := by
  have he : S ∈ stableSets S F := mem_stable.mpr ⟨Subset.refl _,fixed_support hf⟩
  have hh := single_le_sum (f := slackAt F) (fun _ _ => Nat.zero_le _) he
  rw [← closure_decomposition hf,slackAt,induces_all hf] at hh
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
