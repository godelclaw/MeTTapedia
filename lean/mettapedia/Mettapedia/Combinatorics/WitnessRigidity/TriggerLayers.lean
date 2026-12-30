import Mettapedia.Combinatorics.WitnessRigidity.TriggerRunnerUp

/-!
# Zero slices and counts indexed by the active set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}


def avoid (F : Finset (Finset I)) (E : Finset I) := F.filter (Disjoint E)

omit [Fintype I] in
theorem mem_avoid : T ∈ avoid F E ↔ T ∈ F ∧ Disjoint E T := mem_filter

omit [Fintype I] in
theorem avoid_in (hf : F ⊆ S.powerset) (E : Finset I) :
    avoid F E ⊆ (S \ E).powerset := by
  intro T ht
  obtain ⟨hm,hd⟩ := mem_avoid.mp ht
  exact mem_powerset.mpr fun _ hj =>
    mem_sdiff.mpr ⟨mem_powerset.mp (hf hm) hj,disjoint_right.mp hd hj⟩

omit [Fintype I] in
theorem avoid_union (F : Finset (Finset I)) (T E : Finset I) :
    avoid F (T ∪ E) = avoid (avoid F T) E := by
  ext
  simp only [mem_avoid,disjoint_union_left,and_assoc]

omit [Fintype I] in
theorem avoid_full (S E : Finset I) : avoid S.powerset E = (S \ E).powerset := by
  refine Subset.antisymm (avoid_in (Subset.refl _) E) fun T ht => mem_avoid.mpr ?_
  have h := mem_powerset.mp ht
  exact ⟨mem_powerset.mpr (h.trans sdiff_subset),disjoint_right.mpr fun _ hj =>
    (mem_sdiff.mp (h hj)).2⟩

theorem count_at (hf : F ⊆ S.powerset) (he : E ⊆ S) :
    (((cube S).filter fun x => passive x ∈ F).filter fun x => active x = E).card =
      (avoid F E).card := by
  have hp {T} (ht : T ∈ avoid F E) : passive (paint E T) = T :=
    passive_paint fun _ hi => mem_compl.mpr (disjoint_right.mp (mem_avoid.mp ht).2 hi)
  have heq : (((cube S).filter fun x => passive x ∈ F).filter fun x => active x = E) =
      (avoid F E).image (paint E) := by
    ext x
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨_,h⟩,rfl⟩
      exact ⟨_,mem_avoid.mpr ⟨h,disjoint_right.mpr fun _ hi => mem_compl.mp
        (Trigger.disjoint _ hi)⟩,paint_pair x⟩
    rintro ⟨T,ht,rfl⟩
    have hm := (mem_avoid.mp ht).1
    exact ⟨⟨paint_in he (mem_powerset.mp (hf hm)),by rwa [hp ht]⟩,painted _ _⟩
  rw [heq]
  exact card_image_iff.mpr fun _ ht _ hu h =>
    (hp ht).symm.trans ((congrArg passive h).trans (hp hu))

theorem by_active (hf : F ⊆ S.powerset) (H : Finset I → Prop) :
    total S F H =
      ∑ E ∈ S.powerset.filter (fun E => H (hits F E)), (avoid F E).card := by
  unfold total tally
  have hm : ∀ x ∈ (cube S).filter (Good F H),
      active x ∈ S.powerset.filter (fun E => H (hits F E)) := by
    intro x hx
    obtain ⟨hc,_,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_powerset.mpr (active_in hc),hh⟩
  rw [card_eq_sum_card_fiberwise (f := active) hm]
  refine sum_congr rfl fun E he => ?_
  obtain ⟨hs,hh⟩ := mem_filter.mp he
  rw [← count_at hf (mem_powerset.mp hs)]
  congr 1
  ext x
  by_cases hx : active x = E <;> simp [hx,Good,hh]

theorem maximum_by_active (S : Finset I) (H : Finset I → Prop) :
    best S H = ∑ E ∈ S.powerset.filter H, 2^(S \ E).card := by
  rw [← full,by_active (Subset.refl _)]
  refine sum_congr ?_ fun E _ => by rw [avoid_full,card_powerset]
  exact filter_congr fun E he => by rw [hit_power,inter_eq_left.mpr (mem_powerset.mp he)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
