import Mettapedia.Combinatorics.WitnessRigidity.MaskUniqueCopies

/-!
# Exact optimality of the Houston–Goucher–Johnston mask count

The statement uses only Mathlib constants. The finite type of copies
allows repetition and the signs may be chosen independently.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskOptimal
open Finset
open scoped Classical

noncomputable section

theorem signed_copies :
    ∀ n : ℕ,
     let B := (univ : Finset (Fin n)).powerset.filter fun b => b.Nonempty ∧ 2 ≤ b.card
     let F := B.powerset.filter fun P => ∀ b ∈ P, ∀ c ∈ P, b ≠ c → Disjoint b c
     let M := fun (P : Finset (Finset (Fin n))) (i j : Fin n) =>
       let U := P.biUnion id
       if (if i ∈ U then j ≠ i ∧ ∃ b ∈ P, i ∈ b ∧ j ∈ b
           else j = i ∨ j ∈ U) then (1:ℤ) else 0
     IsLeast {k : ℕ | ∃ (T : Type) (_ : Fintype T)
         (p : T → Finset (Finset (Fin n))) (c : T → ℤ),
       Fintype.card T = k ∧ (∀ t, p t ∈ F) ∧ (∀ t, |c t| = 1) ∧
       ∀ s : Equiv.Perm (Fin n),
         (∑ t, c t * ∏ i, M (p t) i (s i)) = (s.sign : ℤ)}
       (∑ P ∈ F, P.card.factorial) := by
  intro n B F M
  have families : F = CycleMask.families (Fin n) := by
    ext P
    simp only [F,B,CycleMask.families,OrderedBlocks.member,Finset.mem_filter,
      mem_powerset,subset_iff,OrderedBlocks.block,OrderedBlocks.minimum]
  have masks : M = CycleMask.mask := by
    funext P i j
    by_cases h : CycleMask.accepts P i j
    · rw [CycleMask.mask,ite_eq_left h]
      exact ite_eq_left h
    · rw [CycleMask.mask,ite_eq_right h]
      exact ite_eq_right h
  rw [families,masks]
  obtain ⟨d,p,c,h,a⟩ := MaskUnique.realize (Fin n)
  constructor
  · refine ⟨MaskUnique.Tokens (Fin n),inferInstance,p,c,d,h.1,a,?_⟩
    intro s
    simpa only [MaskUnique.entry,Int.cast_id] using h.2 s
  · rintro k ⟨T,_,q,w,rfl,hq,hw,e⟩
    have g : MaskUnique.expansion q w := by
      refine ⟨hq,fun s => ?_⟩
      simpa only [MaskUnique.entry,Int.cast_id] using e s
    exact MaskUnique.copies g (fun t => (hw t).le)

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskOptimal
