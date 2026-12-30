import Mettapedia.Combinatorics.WitnessRigidity.VertexCurvePivots

/-!
# Equality forces the zero word and every minimal heavy trace
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}

variable {X A C : Finset I}


structure Optimal (S R : Finset I) (G : Finset (Finset I)) (k l : ℕ) : Prop
    extends Transversal S R G where
  length : S.card = k+l+1
  pos : 0 < l
  sparse : 2*l < S.card
  cost : (tailFamily S k).card = distance (tailFamily S k) G + (2*l).choose l + 2

theorem Optimal.dim (h : Optimal S R G k l) :
    l < R.card ∧ 2*l ≤ R.card + 1 ∧ R.card ≤ 2*l :=
  let he := graph_equality h.length h.sparse.le h.toTransversal h.cost
  ⟨he.1,he.2.1,he.2.2.1⟩

theorem Optimal.completes (h : Optimal S R G k l) (hd : D ∈ cap R l ∨ D = ∅) :
    ∃ T ∈ tailFamily S k ∩ G, T ∩ R = D := by
  have he := (graph_equality h.length h.sparse.le h.toTransversal h.cost).2.2.2
  have ht : D ∈ restrictTo R (tailFamily S k ∩ G) := by
    rw [← he,tail_traces h.length h.sites,mem_insert]
    exact hd.symm
  exact mem_image.mp ht

theorem Optimal.zero (h : Optimal S R G k l) : ∅ ∈ G := by
  obtain ⟨T,ht,he⟩ := h.completes (.inr rfl)
  obtain ⟨ht,hg⟩ := mem_inter.mp ht
  rcases mem_tail.mp ht with rfl|⟨hs,hc⟩
  · exact hg
  have hu : T ⊆ S \ R := fun i hi =>
    mem_sdiff.mpr ⟨hs hi,fun hm => notMem_empty i (he ▸ mem_inter.mpr ⟨hi,hm⟩)⟩
  have ha := card_le_card hu
  rw [card_sdiff_of_subset h.sites] at ha
  have := h.length
  have := h.dim
  omega

theorem Optimal.force (h : Optimal S R G k l) (hd : D ⊆ R)
    (hc : D.card = R.card-l) : D ∪ (S \ R) ∈ G := by
  have hh := h.dim
  have hp : D ∈ cap R l := mem_cap.mpr ⟨hd,by rw [card_sdiff_of_subset hd]; omega⟩
  obtain ⟨T,ht,he⟩ := h.completes (.inl hp)
  obtain ⟨ht,hg⟩ := mem_inter.mp ht
  rcases mem_tail.mp ht with rfl|⟨hs,hu⟩
  · rw [← he,empty_inter,card_empty] at hc
    omega
  have ha : T ⊆ D ∪ (S \ R) := by
    rw [← he]
    intro i hi
    have := hs hi
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have hw := card_union_le D (S \ R)
  rw [card_sdiff_of_subset h.sites] at hw
  have := h.length
  have := h.sparse
  rwa [← eq_of_subset_of_card_le ha (by omega)]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
