import Mettapedia.Combinatorics.WitnessRigidity.BoundedMiddle

/-!
# The same partitions cover small sets and all described intermediate sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts Isolation
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}

variable {X : Type*} [Fintype X] [Fintype Y]


omit [Fintype Y] in
theorem reserve {Z : Type*} [Fintype Z] [Nonempty Z] (L : ℕ → Finset Z) (T : Finset Z)
    (hl : ∀ i < a, 2^(i+1) * (L i).card ≤ Fintype.card Z)
    (ht : 2^(a+1)*T.card ≤ Fintype.card Z) :
    ∃ z, z ∉ T ∧ ∀ i < a, z ∉ L i := by
  let U i := if i = a then T else L i
  have hh (i : ℕ) (hi : i < a+1) : 2^(i+1) * (U i).card ≤ Fintype.card Z := by
    unfold U
    split
    · next he => subst i;exact ht
    exact hl i (by omega)
  have hc : ((range (a+1)).biUnion U).card < Fintype.card Z :=
    card_biUnion_le.trans_lt (dyadic _ (fun i => (U i).card) _ Fintype.card_pos hh)
  by_contra! h
  have hz : univ ⊆ (range (a+1)).biUnion U := by
    intro z _
    by_cases hT : z ∈ T
    · exact mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),by simpa [U]⟩
    obtain ⟨i,hi,hu⟩ := h z hT
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),by simpa [U,ne_of_lt hi]⟩
  exact hc.not_ge (by simpa using card_le_card hz)

theorem simultaneous_rounds (e : Y ↪ Seat B m) (hb : 0 < B) (hm : 0 < m)
    (h : Enough (Fintype.card Y) B a d) (ha : a ≤ B)
    (A : X → Finset Y) (hx : Fintype.card X ≤ 2^a) :
    ∃ σ : Draws B m (d+2), ∀ S : Finset Y, S.Nonempty →
      (S.card ≤ a ∨ ((∃ x, A x = S) ∧ 8*S.card ≤ B)) →
      ∃ i j, (S ∩ block e (σ i) j).card = 1 := by
  obtain ⟨σ,ht,hl⟩ := reserve (a := a) (fun i => loss e (d+2) (i+1))
    (missedMiddle d e A a)
    (fun i hi => loss_bound e hb hm h ha (Nat.succ_pos i) hi) (medium_count hm e A hx)
  refine ⟨σ,?_⟩
  intro S hS hs
  have hp := card_pos.mpr hS
  have hh : S.card ≤ B := hs.elim (fun h => h.trans ha) (fun h => by have := h.2;omega)
  by_contra! hn
  have hf : σ ∈ lost e (d+2) S := Fintype.mem_piFinset.mpr
    (fun i => missed e S (σ i) (by omega) (hn i))
  by_cases hu : S.card ≤ a
  · apply hl (S.card-1) (by omega)
    rw [Nat.sub_add_cancel hp]
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hf⟩
  obtain ⟨⟨x,rfl⟩,hx'⟩ := hs.resolve_left hu
  exact ht (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hu,hx'⟩,hf⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
