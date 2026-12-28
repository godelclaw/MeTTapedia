import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceRestriction

/-!
# Adding the two costs at the common input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype R] [Fintype M]
    {p : SwitchMenu.Cube (L × M) (R × M)} {t : M} {n : ℕ}
variable [Nonempty L] [Nonempty R] [Nonempty M]

def embed (v : L ⊕ M) : Label L R M := Sum.map id Sum.inr v

omit [Fintype L] [Fintype R] [Fintype M] [Nonempty L] [Nonempty R] [Nonempty M] in
theorem embed_injective : Function.Injective (embed (L := L) (M := M) (R := R)) := by
  intro u v he
  cases u <;> cases v <;> simp [embed] at he ⊢ <;> assumption

omit [Nonempty L] [Nonempty R] in
theorem left : Face valid active (embed (L := L) (M := M) (R := R)) (fun x => (x,∅)) := by
  rintro x (i|(j|t)) h
  · exact ⟨.inl i,h,rfl⟩
  · exact (h (Classical.arbitrary M) (by simp)).elim
  · exact ⟨.inr t,h.1.resolve_right (not_not.mpr rfl),rfl⟩

omit [Nonempty L] [Nonempty R] in
theorem right : Face valid active (Sum.inr : R ⊕ M → Label L R M)
    (fun x => (univ,xᶜ)) := by
  rintro x (i|(j|t)) h
  · exact (h (Classical.arbitrary M) (mem_univ _)).elim
  · exact ⟨.inl j,by simpa [active,valid] using h,rfl⟩
  · have hh : ready xᶜᶜ t := h.2.resolve_right (not_not.mpr rfl)
    exact ⟨.inr t,by simpa [active] using hh,rfl⟩

omit [Nonempty L] [Nonempty R] in
theorem lower (s : Schedule (valid (L := L) (R := R) (M := M)) n) :
    Fintype.card L + Fintype.card R + 2 * Fintype.card M ≤ n+1 := by
  obtain ⟨l,hl⟩ := left.up embed_injective s (fun _ _ h => ⟨h,le_rfl⟩)
  obtain ⟨r,hr⟩ := right.down Sum.inr_injective s
    (fun _ _ h => ⟨le_rfl,compl_subset_compl.mpr h⟩)
  have hu := peak l
  have hv := peak r
  simp only [hl] at hu
  simp only [hr,compl_univ] at hv
  have hh := s.bound (univ,∅)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
