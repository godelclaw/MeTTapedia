import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceColumn

/-!
# Every selector climbs through a forced number of phases before the top
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype M] [Nonempty L] [Nonempty M]
    {S : Finset L} {U : Finset M} {x y : Finset (L × M)} {t : M} {i : L} {n : ℕ}

omit [Fintype M] [Nonempty L] [Nonempty M] in
theorem complete {w : L ⊕ M} (h : U.Nonempty) (hw : active (univ ×ˢ U) w) :
    ∃ t ∈ U, w = .inr t := by
  cases w with
  | inl i =>
    obtain ⟨t,ht⟩ := h
    exact (hw t (mem_product.mpr ⟨mem_univ _,ht⟩)).elim
  | inr t =>
    obtain ⟨i,hi⟩ := hw.2
    exact ⟨t,(mem_product.mp hi).2,rfl⟩

omit [Fintype M] [Nonempty L] [Nonempty M] in
theorem strip (s : Schedule (active (L := L) (M := M)) n) (hu : U.Nonempty) :
    Fintype.card L + U.card ≤ s.level (univ ×ˢ U) + 1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨t,ht,he⟩ := complete hu (s.valid (univ ×ˢ U))
    by_cases h : (U.erase t).Nonempty
    · have hh := ih _ (erase_ssubset ht) h
      rw [card_erase_of_mem ht] at hh
      have hl : s.level (univ ×ˢ U.erase t) < s.level (univ ×ˢ U) := by
        refine s.changed ?_ ?_
        · intro p hp
          obtain ⟨hl,hr⟩ := mem_product.mp hp
          exact mem_product.mpr ⟨hl,erase_subset _ _ hr⟩
        · intro hn
          have ha := s.valid (univ ×ˢ U.erase t)
          rw [hn,he] at ha
          obtain ⟨_,hi⟩ := ha.2
          exact notMem_erase _ _ (mem_product.mp hi).2
      omega
    · have hx : U = {t} := by
        rw [← insert_erase ht,not_nonempty_iff_eq_empty.mp h,insert_empty_eq]
      rw [hx,card_singleton]
      exact Nat.add_le_add_right (singleton s t) _

omit [Nonempty L] in
theorem peak (s : Schedule (active (L := L) (M := M)) n) :
    Fintype.card L + Fintype.card M ≤ s.level univ + 1 := by
  simpa using strip s (univ_nonempty (α := M))

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
