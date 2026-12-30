import Mettapedia.Combinatorics.WitnessRigidity.TriggerIntervals

/-!
# One set of coordinates describes all tight zero slices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


def Agrees (F V : Finset (Finset I)) (L : Finset I) :=
  ∀ T ∈ V, avoid F T = (L \ T).powerset

def singletons (S : Finset I) (F : Finset (Finset I)) := S.filter fun i => {i} ∈ F

theorem recover_set (hf : F ⊆ S.powerset) (hr : avoid F T = R.powerset) :
    R = singletons S F \ T := by
  ext j
  have he : j ∈ R ↔ {j} ∈ avoid F T := by rw [hr,mem_powerset,singleton_subset_iff]
  rw [he,mem_avoid,mem_sdiff,singletons,mem_filter,disjoint_singleton_right]
  exact ⟨fun h => ⟨⟨singleton_subset_iff.mp (mem_powerset.mp (hf h.1)),h.1⟩,h.2⟩,
    fun h => ⟨h.1.2,h.2⟩⟩

theorem recover_all (hf : F ⊆ S.powerset)
    (h : ∀ T ∈ V, ∃ R ⊆ S \ T, avoid F T = R.powerset) :
    Agrees F V (singletons S F) := by
  intro T ht
  obtain ⟨R,_,hr⟩ := h T ht
  rw [hr,← recover_set hf hr]

theorem agrees_iff :
    Agrees F V L ↔ ∀ D, (∃ T ∈ V, Disjoint T D) → (D ∈ F ↔ D ⊆ L) := by
  constructor
  · rintro h D ⟨T,ht,hd⟩
    have he := h T ht
    rw [← avoid_full] at he
    simpa [mem_avoid,hd] using Finset.ext_iff.mp he D
  intro h T ht
  rw [← avoid_full]
  ext D
  by_cases hd : Disjoint T D
  · simp [mem_avoid,hd,h D ⟨T,ht,hd⟩]
  simp [mem_avoid,hd]

theorem Agrees.empty (h : Agrees F V L) (hv : V.Nonempty) : ∅ ∈ F := by
  obtain ⟨T,ht⟩ := hv
  exact (agrees_iff.mp h _ ⟨T,ht,disjoint_empty_right _⟩).mpr (empty_subset _)

theorem Agrees.send (h : Agrees F V L) (ht : T ∈ V) :
    CanSend F E T ↔ E ∩ L ⊆ T ∧ T ⊆ E := by
  by_cases he : T ⊆ E
  · have hc := can_union (T := T) (E := E \ T) disjoint_sdiff_self_right F
    rw [union_sdiff_of_subset he,h T ht,hit_power] at hc
    rw [hc,and_iff_left he]
    have hu : (E \ T) ∩ (L \ T) = (E ∩ L) \ T := by
      ext i
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [hu,sdiff_eq_empty_iff_subset]
  simp [CanSend,he]

theorem Agrees.trace (h : Agrees F V L) (ht : T ∈ V) (hc : CanSend F E T) :
    T ∩ L = E ∩ L := by
  obtain ⟨hl,he⟩ := (h.send ht).mp hc
  exact Subset.antisymm (inter_subset_inter he (Subset.refl _))
    (subset_inter hl inter_subset_right)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
