import Mettapedia.Combinatorics.WitnessRigidity.ObservationDegree

/-!
# The least subfamily preserving the first failures

Test constraints in priority order, with smaller names first.
The observer can delete fewer than k names before asking for
the first failure. The set of all possible answers is exactly
the set needed to preserve the answers themselves.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I X : Type*} [LinearOrder I] {B : I → X → Prop} {D E : Set X}
  {S T U A : Finset I} {x : X} {i j : I} {k m : ℕ}

/-- B i x means that constraint i fails at state x. -/
def First (B : I → X → Prop) (S A : Finset I) (x : X) (i : I) :=
  i ∈ S ∧ i ∉ A ∧ B i x ∧ ∀ j ∈ S, j ∉ A → B j x → i ≤ j

def Preserves (B : I → X → Prop) (D : Set X) (k : ℕ) (S T : Finset I) :=
  ∀ x ∈ D, ∀ A : Finset I, A.card < k → ∀ i, First B S A x i ↔ First B T A x i

open scoped Classical in
noncomputable def core (B : I → X → Prop) (D : Set X) (k : ℕ) (S : Finset I) :=
  S.filter (fun i => ∃ x ∈ D, ∃ A : Finset I, A.card < k ∧ First B S A x i)

theorem First.mem (h : First B S A x i) : i ∈ S := h.1

theorem First.unique (h : First B S A x i) (g : First B S A x j) : i = j :=
  le_antisymm (h.2.2.2 _ g.1 g.2.1 g.2.2.1) (g.2.2.2 _ h.1 h.2.1 h.2.2.1)

theorem First.restrict (h : First B S A x i) (sub : T ⊆ S) (hi : i ∈ T) :
    First B T A x i :=
  ⟨hi,h.2.1,h.2.2.1,fun j hj => h.2.2.2 j (sub hj)⟩

theorem exists_first (hi : i ∈ S) (keep : i ∉ A) (bad : B i x) :
    ∃ j, First B S A x j := by
  classical
  let L := S.filter fun j => j ∉ A ∧ B j x
  have ne : L.Nonempty := ⟨i,mem_filter.mpr ⟨hi,keep,bad⟩⟩
  obtain ⟨u,v,w⟩ := mem_filter.mp (L.min'_mem ne)
  exact ⟨_,u,v,w,fun j hj a b => L.min'_le j (mem_filter.mpr ⟨hj,a,b⟩)⟩

open scoped Classical

theorem mem_core : i ∈ core B D k S ↔
    ∃ x ∈ D, ∃ A : Finset I, A.card < k ∧ First B S A x i := by
  rw [core,mem_filter]
  exact ⟨And.right,fun e => ⟨by obtain ⟨_,_,_,_,h⟩ := e; exact h.1,e⟩⟩

theorem core_subset : core B D k S ⊆ S := filter_subset ..

theorem core_mono (d : E ⊆ D) (b : m ≤ k) :
    core B E m S ⊆ core B D k S := by
  intro i hi
  obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp hi
  exact mem_core.mpr ⟨x,d hx,A,ha.trans_le b,g⟩

theorem Preserves.necessary (h : Preserves B D k S T) : core B D k S ⊆ T := by
  intro i hi
  obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp hi
  exact ((h x hx A ha i).mp g).1

theorem preserves_iff (sub : T ⊆ S) :
    Preserves B D k S T ↔ core B D k S ⊆ T := by
  refine ⟨Preserves.necessary,?_⟩
  intro c x hx A ha i
  have down {j} (h : First B S A x j) : First B T A x j :=
    h.restrict sub (c (mem_core.mpr ⟨x,hx,A,ha,h⟩))
  refine ⟨down,fun h => ?_⟩
  obtain ⟨j,hj⟩ := exists_first (sub h.1) h.2.1 h.2.2.1
  rwa [h.unique (down hj)]

theorem preserves_core : Preserves B D k S (core B D k S) :=
  (preserves_iff core_subset).mpr (Subset.refl _)

theorem Preserves.eq (h : Preserves B D k S T) :
    core B D k S = core B D k T := by
  ext i
  simp only [mem_core]
  exact exists_congr fun x => and_congr_right fun hx =>
    exists_congr fun A => and_congr_right (fun ha => h x hx A ha i)

theorem condition (d : E ⊆ D) (b : m ≤ k) :
    core B E m (core B D k S) = core B E m S :=
  ((preserves_iff core_subset).mpr (core_mono d b)).eq.symm

theorem merge : core B D k (core B D k S ∪ core B D k T) = core B D k (S ∪ T) := by
  apply Eq.symm
  apply Preserves.eq
  apply (preserves_iff (union_subset_union core_subset core_subset)).mpr
  intro i hi
  obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp hi
  rcases mem_union.mp g.1 with h|h
  · exact mem_union_left _ (mem_core.mpr ⟨x,hx,A,ha,g.restrict subset_union_left h⟩)
  exact mem_union_right _ (mem_core.mpr ⟨x,hx,A,ha,g.restrict subset_union_right h⟩)

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
