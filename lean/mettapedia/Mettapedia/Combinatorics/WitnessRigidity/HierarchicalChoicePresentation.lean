import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceDegree

/-!
# Numbering the leaves of a read-once formula
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
open SeedChoice Disclosure Disclosure.Strategy
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
variable {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
variable {Z : Type*} {S : Set Z} {F : (Z → Bool) → Prop}


theorem present (h : Once S F) : Presented S F := by
  induction h with
  | atom z =>
    refine ⟨Unit,inferInstance,inferInstance,inferInstance,fun _ => z,leaf,?_,?_,base,fun _ => Iff.rfl⟩
    · exact fun _ _ _ => Subsingleton.elim _ _
    ext x
    simp [eq_comm]
  | @join S T F G all hd _ _ ih ih' =>
    obtain ⟨I,_,_,_,u,f,hi,hu,hf,ha⟩ := ih
    obtain ⟨J,_,_,_,v,g,hj,hv,hg,hb⟩ := ih'
    have hne (i j) : u i ≠ v j := by
      intro he
      apply hd (u i)
      · rw [← hu]; exact Set.mem_range_self _
      rw [← hv,he]; exact Set.mem_range_self _
    refine ⟨I ⊕ J,inferInstance,inferInstance,inferInstance,Sum.elim u v,joinBits all f g,
      ?_,?_,join_full _ hf hg,?_⟩
    · intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (hi hab)
        | inr j => exact (hne _ _ hab).elim
      | inr i =>
        cases b with
        | inl j => exact (hne _ _ hab.symm).elim
        | inr j => exact congrArg Sum.inr (hj hab)
    · rw [← hu,← hv]
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        cases i
        · exact Or.inl (Set.mem_range_self _)
        exact Or.inr (Set.mem_range_self _)
      rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      exact ⟨Sum.inr j,rfl⟩
    intro x
    dsimp only
    rw [ha,hb]
    exact join_value all f g (x ∘ Sum.elim u v)

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
