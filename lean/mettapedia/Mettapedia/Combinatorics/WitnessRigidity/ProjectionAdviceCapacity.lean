import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceSymmetry

/-!
# The exact number of coordinates served by one bounded response
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {s t : Finset I} {i j : I} {δ : ℝ} {p : Response I}

theorem Serves.transfer (h : Serves δ s p) (ht : t.card ≤ s.card) :
    Serves δ t (ProjectionAdvice.maj t) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥t ≤ Fintype.card ↥s by simpa)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair
    (Subtype.val : ↥t → I) (fun a => (j a).val)
    Subtype.val_injective (Subtype.val_injective.comp j.injective)
  have he' : e.symm.toEmbedding '' (↑s : Set I) ⊇ ↑t := by
    intro x hx
    exact ⟨_,(j ⟨x,hx⟩).property,by
      change e.symm (j ⟨x,hx⟩).val = x
      rw [← he,e.symm_apply_apply]⟩
  apply Serves.maj (p := ProjectionAdvice.maj (s.map e.symm.toEmbedding))
  intro i hi
  obtain ⟨a,ha,rfl⟩ := he' hi
  exact (h.maj a ha).trans_eq (maj_score e.symm s a).symm

def eligible (I : Type*) [Fintype I] [DecidableEq I] (δ : ℝ) : Finset (Finset I) :=
  univ.filter fun s => Serves δ s (maj s)

def capacity (I : Type*) [Fintype I] [DecidableEq I] (δ : ℝ) :=
  (eligible I δ).sup card

theorem attained (I : Type*) [DecidableEq I] [Fintype I] (δ : ℝ) :
    ∃ s : Finset I, Serves δ s (maj s) ∧ capacity I δ = s.card := by
  have hn : (eligible I δ).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,fun i hi => (notMem_empty _ hi).elim⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image _ card hn
  exact ⟨s,(mem_filter.mp hs).2,le_antisymm (Finset.sup_le hmax) (le_sup hs)⟩

theorem Serves.limit (h : Serves δ s p) : s.card ≤ capacity I δ :=
  le_sup (mem_filter.mpr ⟨mem_univ _,h.maj⟩ : s ∈ eligible I δ)

theorem fits : s.card ≤ capacity I δ ↔ Serves δ s (maj s) := by
  obtain ⟨t,ht,he⟩ := attained I δ
  exact ⟨fun h => ht.transfer (h.trans_eq he),Serves.limit⟩

theorem criterion : s.card ≤ capacity I δ ↔ s.card * threshold I δ ≤ mass s :=
  fits.trans serves_iff

theorem one (h : δ ≤ 1) (i : I) : 1 ≤ capacity I δ := by
  have hs : Serves δ {i} (projection i) := by
    intro j hj
    rw [mem_singleton.mp hj,perfect,threshold,threshold]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using hs.limit

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
