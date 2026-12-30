import Mettapedia.Combinatorics.WitnessRigidity.VertexCurvePairs

/-!
# A parity obstruction to optimal affine completion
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


theorem Optimal.heavy (h : Optimal S R G k l) (hd : D ⊆ R)
    (hu : R.card-l ≤ D.card) (hg : D ∈ G) : k < D.card := by
  have hh := h.dim
  have hv : D ∈ cap R l := mem_cap.mpr ⟨hd,by rw [card_sdiff_of_subset hd]; omega⟩
  obtain ⟨T,ht,he⟩ := h.completes (.inl hv)
  have he' : T = D := h.inj (mem_inter.mp ht).2 hg (he.trans (inter_eq_left.mpr hd).symm)
  rcases mem_tail.mp (mem_inter.mp ht).1 with hz|hh
  · rw [← he',hz,card_empty] at hu
    omega
  exact he' ▸ hh.2

theorem Optimal.parity (h : Optimal S R G k l) (hg : Coset S G) :
    S.card = 2*l+1 ∧ R.card = 2*l ∧ l % 2 = 1 := by
  have hh := h.dim
  have hn := h.length
  have ht := h.pos
  have hs := h.sparse
  have he (r : ℕ) (hl : R.card-l ≤ r) (hr : r ≤ R.card) (ha : r % 2 = 0) : k < r := by
    obtain ⟨D,hd,hc⟩ := exists_subset_card_eq hr
    rw [← hc] at ha hl ⊢
    exact h.heavy hd hl (h.even hg hd ha)
  by_cases ho : (R.card-l)%2 = 0
  · have := he _ le_rfl (Nat.sub_le _ _) ho
    omega
  have := he (R.card-l+1) (by omega) (by omega) (by omega)
  omega

theorem Optimal.not_face (h : Optimal S R (face Z R) k l) : False := by
  have hh := h.dim
  have hn := h.length
  have hs := h.sparse
  have hz : Z ⊆ R := by simpa [mem_face,Finset.symmDiff_def] using h.zero
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (Nat.sub_le R.card l)
  have := h.heavy hd hc.ge
    (mem_face.mpr (symmDiff_subset_union.trans (union_subset hd hz)))
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
