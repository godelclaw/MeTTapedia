import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandEdges

/-!
# Restricting to columns that still need a positive observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def sources (V : Finset (Finset I)) := univ.filter fun i => ∃ j, Deficit V i j

theorem mem_sources : i ∈ sources V ↔ ∃ j, Deficit V i j := by simp [sources]

theorem reduced (hv : Recognizes V (k+1)) (ht : T ∈ V) :
    (T ∩ sources V).card ≤ k := by
  by_cases h : T.Nonempty
  · obtain ⟨i,hi,hh⟩ := T.exists_max_image (fun x => (column V x).card) h
    have hn : i ∉ sources V := by
      intro hi'
      obtain ⟨j,hj⟩ := mem_sources.mp hi'
      exact (hv.rank_lt hj).not_ge (hh _ ((deficit_iff.mp hj).2 _ ht hi))
    have he : T ∩ sources V ⊂ T := ⟨inter_subset_left,fun hs => hn (mem_inter.mp (hs hi)).2⟩
    exact Nat.le_of_lt_succ ((card_lt_card he).trans_le (hv.small _ ht))
  simp [not_nonempty_iff_eq_empty.mp h]

def project (V : Finset (Finset I)) (S : Finset I) : Finset (Finset (↥S)) :=
  V.image fun T => univ.filter fun i => i.val ∈ T

omit [Fintype I] in
theorem project_size (V : Finset (Finset I)) (S : Finset I) :
    (project V S).card ≤ V.card := card_image_le

omit [Fintype I] in
theorem project_cap (T S : Finset I) :
    (univ.filter fun i : ↥S => i.val ∈ T).card ≤ (T ∩ S).card := by
  apply card_le_card_of_injOn Subtype.val
  · exact fun i hi => mem_inter.mpr ⟨(mem_filter.mp hi).2,i.property⟩
  exact Subtype.val_injective.injOn

omit [Fintype I] in
theorem project_deficit {x y : ↥S} :
    Deficit (project V S) x y ↔ Deficit V x.val y.val := by
  rw [deficit_iff,deficit_iff]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨fun he => hn (Subtype.ext he),fun T ht hi => ?_⟩
    exact (mem_filter.mp (h _ (mem_image_of_mem
      (fun T => univ.filter fun i : ↥S => i.val ∈ T) ht) (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
  rintro ⟨hn,h⟩
  refine ⟨fun he => hn (congrArg Subtype.val he),fun R hr hi => ?_⟩
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hr
  exact mem_filter.mpr ⟨mem_univ _,h T ht (mem_filter.mp hi).2⟩

theorem restricted (hv : Recognizes V (k+1)) :
    Recognizes (project V (sources V)) k := by
  refine ⟨?_,?_,?_⟩
  · intro x y he
    by_contra hn
    have hf := project_deficit.mp (show Deficit (project V (sources V)) x y from ⟨hn,he.le⟩)
    have hg := project_deficit.mp (show Deficit (project V (sources V)) y x from ⟨Ne.symm hn,he.ge⟩)
    exact (hv.rank_lt hf).not_ge (hv.rank_lt hg).le
  · intro x y
    obtain ⟨T,ht,hx,hy⟩ := hv.meets x.val y.val
    exact ⟨_,mem_image_of_mem (fun T => univ.filter fun i : ↥(sources V) => i.val ∈ T) ht,
      mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  exact (project_cap ..).trans (reduced hv hs)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
