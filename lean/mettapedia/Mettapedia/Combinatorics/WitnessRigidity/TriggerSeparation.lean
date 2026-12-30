import Mettapedia.Combinatorics.WitnessRigidity.TriggerAgreementOn

/-!
# Exact characterization by a separating set of coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def Separates (V : Finset (Finset I)) (L : Finset I) := Set.InjOn (· ∩ L) V

omit [Fintype I] in
theorem Agrees.unique (h : Agrees F V L) (hl : Separates V L) (E : Finset I) :
    (targets V F E).card ≤ 1 := by
  refine card_le_one.mpr fun T ht U hu => ?_
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  obtain ⟨hu,hd⟩ := mem_filter.mp hu
  exact hl ht hu ((h.trace ht hc).trans (h.trace hu hd).symm)

omit [Fintype I] in
theorem Agrees.conflict (h : Agrees F V L) (ht : T ∈ V) (hu : U ∈ V)
    (he : T ∩ L = U ∩ L) :
    T ∈ targets V F (T ∪ U) ∧ U ∈ targets V F (T ∪ U) := by
  rw [targets,mem_filter,mem_filter,h.send ht,h.send hu,
    union_inter_distrib_right,he,union_idempotent]
  exact ⟨⟨ht,he ▸ (inter_subset_left (s₁ := T) (s₂ := L)),subset_union_left⟩,
    ⟨hu,inter_subset_left,subset_union_right⟩⟩

omit [Fintype I] in
theorem Agrees.separates (h : Agrees F V L) (hv : V ⊆ S.powerset)
    (hu : ∀ E ⊆ S, (avoid F E).Nonempty → (targets V F E).card ≤ 1) :
    Separates V L := by
  intro T ht U he hh
  have ha := union_subset (mem_powerset.mp (hv ht)) (mem_powerset.mp (hv he))
  have hd : (avoid F (T ∪ U)).Nonempty :=
    ⟨∅,mem_avoid.mpr ⟨h.empty ⟨T,ht⟩,disjoint_empty_right _⟩⟩
  have hc := h.conflict ht he hh
  exact card_le_one_iff.mp (hu _ ha hd) hc.1 hc.2

theorem interval_extremizers (hf : F ⊆ S.powerset) (hv : V ⊆ S.powerset) :
    possible S F V = space S V ↔
      ∃ L ⊆ S, Separates V L ∧ Agrees F V L := by
  rw [interval_eq hf hv]
  constructor
  · rintro ⟨ha,hu⟩
    have h := recover_all hf ha
    exact ⟨_,filter_subset _ _,h.separates hv hu,h⟩
  rintro ⟨L,hl,hs,ha⟩
  exact ⟨fun T ht => ⟨_,sdiff_subset_sdiff hl (Subset.refl _),ha T ht⟩,
    fun E _ _ => ha.unique hs E⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
