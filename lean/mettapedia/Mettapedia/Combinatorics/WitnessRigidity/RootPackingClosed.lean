import Mettapedia.Combinatorics.WitnessRigidity.RootPackingAdvance

/-!
# A failed augmentation produces a closed configuration
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}
variable [Fintype X] [Fintype I]

def tally (A : Parts I X) := ∑ i, (A i).card

omit [Fintype X] in
theorem tally_more (h : (A i).card < S.card) :
    tally A < tally (Function.update A i S) := by
  apply sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · simpa [hj] using h.le
    · simp [hj]
  exact ⟨i,mem_univ _,by simpa using h⟩

/-- All points available to an active set already lie in secured sets. -/
theorem Pack.closed (p : Pack G t P) (h : ¬∃ Q, Pack G (Increases t r) Q) :
    ∃ A K, Frame G t r A K ∧ ∀ b, Free K b → ¬ Touch G A b := by
  obtain ⟨A₀,K₀,f₀⟩ := p.start h
  let L : Finset (Parts I X × Parts I X) := univ.filter (fun z => Frame G t r z.1 z.2)
  obtain ⟨⟨A,K⟩,hz,hm⟩ := L.exists_max_image (fun z => tally z.1)
    ⟨(A₀,K₀),mem_filter.mpr ⟨mem_univ _,f₀⟩⟩
  have f : Frame G t r A K := (mem_filter.mp hz).2
  refine ⟨A,K,f,fun b hb ht => ?_⟩
  obtain ⟨i,S,s,hs⟩ := f.segment hb ht
  have g := f.advance ht s hs
  have hi : i ≠ r := by
    rintro rfl
    exact s.bound.not_ge (f.size ▸ card_le_card s.sub)
  have hc := card_le_card s.sub
  rw [f.gap i hi] at hc
  exact (tally_more (show (A i).card < S.card from hc)).not_ge
    (hm (_,_) (mem_filter.mpr ⟨mem_univ _,g⟩))

omit [Fintype X] in
theorem Frame.small (f : Frame G t r A K) :
    (univ.biUnion (fun i => K i \ A i)).card < Fintype.card I := by
  refine lt_of_le_of_lt card_biUnion_le ?_
  have h : (∑ _ : I, 1 : ℕ) = Fintype.card I := by simp
  rw [← h]
  apply sum_lt_sum
  · intro i _
    by_cases hi : i = r
    · simp [hi,f.full]
    · simp [card_sdiff_of_subset (f.sub i),f.gap i hi]
  exact ⟨r,mem_univ _,by simp [f.full]⟩

theorem Pack.leftover (p : Pack G t P) (h : ∑ i, t i < Fintype.card X) :
    ∃ x, Free P x := by
  by_contra! h₁
  have hh : univ ⊆ univ.biUnion P := by
    intro x _
    have he := h₁ x
    unfold Free at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have h₂ := card_le_card hh
  rw [card_univ,p.card] at h₂
  exact h.not_ge h₂

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
