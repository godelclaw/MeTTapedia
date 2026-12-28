import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceRows

/-!
# Filling one column forces a change for each row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype M] [Nonempty L] [Nonempty M]
    {S : Finset L} {U : Finset M} {x y : Finset (L × M)} {t : M} {i : L} {n : ℕ}

def one (S : Finset L) (t : M) := Sᶜ ×ˢ ({t} : Finset M)

omit [Fintype M] [Nonempty L] [Nonempty M] in
theorem incomplete {w : L ⊕ M} (h : S.Nonempty) (hw : active (one S t) w) :
    ∃ i ∈ S, w = .inl i := by
  cases w with
  | inl i =>
    refine ⟨i,?_,rfl⟩
    by_contra hn
    exact hw t (mem_product.mpr ⟨mem_compl.mpr hn,mem_singleton_self _⟩)
  | inr j =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨_,he⟩ := hw.1 i
    exact (mem_compl.mp (mem_product.mp he).1 hi).elim

omit [Fintype M] [Nonempty L] [Nonempty M] in
theorem fill (s : Schedule (active (L := L) (M := M)) n) (t : M) (S : Finset L) :
    s.level (one S t) + S.card ≤ s.level (one ∅ t) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,he⟩ := incomplete h (s.valid (one S t))
      have hh := ih _ (erase_ssubset hi)
      rw [card_erase_of_mem hi] at hh
      have hl : s.level (one S t) < s.level (one (S.erase i) t) := by
        refine s.changed ?_ ?_
        · intro p hp
          obtain ⟨hu,hv⟩ := mem_product.mp hp
          exact mem_product.mpr ⟨compl_subset_compl.mpr (erase_subset _ _) hu,hv⟩
        · intro hn
          have ha := s.valid (one (S.erase i) t)
          rw [← hn,he] at ha
          exact ha t (by simp [one])
      omega
    · rw [not_nonempty_iff_eq_empty.mp h];simp

omit [Fintype M] [Nonempty L] [Nonempty M] in
theorem singleton (s : Schedule (active (L := L) (M := M)) n) (t : M) :
    Fintype.card L ≤ s.level (univ ×ˢ {t}) := by
  have hh := fill s t univ
  simp only [one,compl_empty,card_univ] at hh
  exact le_trans (Nat.le_add_left _ _) hh

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
