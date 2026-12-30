import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveForced

/-!
# Exchanging two coordinates forces every even trace without outside ones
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


theorem Coset.plus (h : Coset S G) (hz : ∅ ∈ G) (ha : A ∈ G) (hb : B ∈ G) : A ∆ B ∈ G := by
  have hh := h.add ha hb hz
  rwa [show A ∆ B ∆ ∅ = A ∆ B by ext; simp [mem_symmDiff]] at hh

theorem Optimal.pairs (h : Optimal S R G k l) (hg : Coset S G)
    (hi : i ∈ R) (hj : j ∈ R) (hne : i ≠ j) : {i,j} ∈ G := by
  have ht := h.pos
  have hd := h.dim
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq
    (show R.card-l-1 ≤ ((R.erase i).erase j).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩),card_erase_of_mem hi]
      omega)
  have he : W ⊆ R.erase i := hw.trans (erase_subset _ _)
  have hs : W ⊆ R := he.trans (erase_subset _ _)
  have h₁ : i ∉ W := fun h => notMem_erase i _ (he h)
  have h₂ : j ∉ W := fun h => notMem_erase j _ (hw h)
  have ha := h.force (insert_subset hi hs) (by rw [card_insert_of_notMem h₁]; omega)
  have hb := h.force (insert_subset hj hs) (by rw [card_insert_of_notMem h₂]; omega)
  convert hg.plus h.zero ha hb using 1
  ext
  simp only [mem_insert,mem_symmDiff,mem_singleton,mem_union,mem_sdiff]
  grind

theorem Optimal.even (h : Optimal S R G k l) (hg : Coset S G)
    (hd : D ⊆ R) (hc : D.card % 2 = 0) : D ∈ G := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hz : D = ∅
    · exact hz.symm ▸ h.zero
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (show 1 < D.card by omega)
    have h₁ : j ∈ D.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
    have h₂ := (erase_ssubset h₁).trans (erase_ssubset hi)
    have hw := ih _ h₂ (h₂.1.trans hd) (by
      rw [card_erase_of_mem h₁,card_erase_of_mem hi]; omega)
    have he := h.pairs hg (hd hi) (hd hj) hne
    convert hg.plus h.zero hw he using 1
    ext
    simp only [mem_insert,mem_symmDiff,mem_singleton,mem_erase]
    grind

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
