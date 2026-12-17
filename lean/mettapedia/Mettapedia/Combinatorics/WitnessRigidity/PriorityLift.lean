import Mettapedia.Combinatorics.WitnessRigidity.PriorityPasses

/-!
# From first failure to deletion tolerance

Any subfamily selection retaining all possible first failures
can be iterated on the residual constraints to give tolerance
of arbitrary deletions. The resulting subfamily may be larger
than the exact minimum.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I X : Type*} [LinearOrder I] {B : I → X → Prop} {D E : Set X}
  {S T U A : Finset I} {x : X} {i j : I} {k m : ℕ}

theorem core_law (B : I → X → Prop) (D : Set X) (k : ℕ) :
    ChoiceLaw (core B D k) := by
  refine ⟨fun _ => core_subset,?_,?_⟩
  · intro S T i sub hi keep
    obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp keep
    exact mem_core.mpr ⟨x,hx,A,ha,g.restrict sub hi⟩
  intro S T sub keep
  exact ((preserves_iff sub).mpr keep).eq.symm

theorem core_drop (keep : core B D 1 S ⊆ T) :
    core B D (k+1) S ⊆ T ∪ core B D k (S \ T) := by
  intro i hi
  by_cases e : i ∈ T
  · exact mem_union_left _ e
  apply mem_union_right
  obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp hi
  obtain ⟨j,h⟩ := exists_first g.1 (notMem_empty _) g.2.2.1
  have hj : j ∈ T := keep (mem_core.mpr ⟨x,hx,∅,by simp,h⟩)
  have ja : j ∈ A := by
    by_contra no
    have le := g.2.2.2 j h.1 no h.2.2.1
    have ge := h.2.2.2 i g.1 (notMem_empty _) g.2.2.1
    exact e (le_antisymm ge le ▸ hj)
  refine mem_core.mpr ⟨x,hx,A.erase j,
    (card_erase_lt_of_mem ja).trans_le (Nat.le_of_lt_succ ha),
    mem_sdiff.mpr ⟨g.1,e⟩,fun a => g.2.1 (mem_erase.mp a).2,g.2.2.1,?_⟩
  intro l hl no u
  obtain ⟨v,f⟩ := mem_sdiff.mp hl
  have ne : l ≠ j := by rintro rfl; contradiction
  exact g.2.2.2 _ v (fun a => no (mem_erase.mpr ⟨ne,a⟩)) u

theorem passes_sufficient {C : Finset I → Finset I}
    (keep : ∀ S, core B D 1 S ⊆ C S) (k : ℕ) (S : Finset I) :
    core B D k S ⊆ passes C k S := by
  induction k generalizing S with
  | zero => intro i hi; simp [mem_core] at hi
  | succ k ih =>
    exact (core_drop (keep _)).trans (union_subset_union (Subset.refl _) (ih _))

theorem passes_preserve {C : Finset I → Finset I} (h : ChoiceLaw C)
    (keep : ∀ S, core B D 1 S ⊆ C S) (k : ℕ) (S : Finset I) :
    Preserves B D k S (passes C k S) :=
  (preserves_iff ((h.passes k).subset S)).mpr (passes_sufficient keep k S)

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
