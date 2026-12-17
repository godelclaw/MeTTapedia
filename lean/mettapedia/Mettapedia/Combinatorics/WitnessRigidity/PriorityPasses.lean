import Mettapedia.Combinatorics.WitnessRigidity.PriorityChains

/-!
# Repeated selection without losing mergeability

Select a subset, remove it and select again. Substitutability
and stability under removing rejected names are preserved. In
particular, local results of any fixed number of passes can be
merged by applying the same procedure to their union.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I : Type*} [DecidableEq I] {C G : Finset I → Finset I}
  {S T U : Finset I} {i : I} {k m : ℕ}

structure ChoiceLaw (C : Finset I → Finset I) : Prop where
  subset : ∀ S, C S ⊆ S
  restrict : ∀ {S T i}, S ⊆ T → i ∈ S → i ∈ C T → i ∈ C S
  stable : ∀ {S T}, S ⊆ T → C T ⊆ S → C S = C T

def follow (C G : Finset I → Finset I) (S : Finset I) := C S ∪ G (S \ C S)

def passes (C : Finset I → Finset I) : ℕ → Finset I → Finset I
  | 0 => fun _ => ∅
  | k+1 => follow C (passes C k)

theorem ChoiceLaw.rest (h : ChoiceLaw C) (sub : S ⊆ T) :
    S \ C S ⊆ T \ C T := by
  intro i hi
  obtain ⟨e,ne⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨sub e,fun a => ne (h.restrict sub e a)⟩

theorem ChoiceLaw.follow (h : ChoiceLaw C) (g : ChoiceLaw G) :
    ChoiceLaw (Priority.follow C G) := by
  constructor
  · intro S
    exact union_subset (h.subset S) ((g.subset _).trans sdiff_subset)
  · intro S T i sub hi keep
    by_cases e : i ∈ C S
    · exact mem_union_left _ e
    have r := mem_sdiff.mpr ⟨hi,e⟩
    exact mem_union_right _ (g.restrict (h.rest sub) r
      ((mem_union.mp keep).resolve_left (fun a => e (h.restrict sub hi a))))
  intro S T sub keep
  have eq := h.stable sub (subset_union_left.trans keep)
  have both : G (T \ C T) ⊆ S \ C S := by
    intro i hi
    have ne := (mem_sdiff.mp (g.subset _ hi)).2
    exact mem_sdiff.mpr ⟨keep (mem_union_right _ hi),eq.symm ▸ ne⟩
  rw [Priority.follow,Priority.follow,g.stable (h.rest sub) both,eq]

theorem ChoiceLaw.passes (h : ChoiceLaw C) (k : ℕ) :
    ChoiceLaw (Priority.passes C k) := by
  induction k with
  | zero =>
    simp only [Priority.passes]
    exact ⟨fun _ => empty_subset _,fun _ _ g => g,fun _ _ => rfl⟩
  | succ k ih => exact h.follow ih

theorem ChoiceLaw.merge (h : ChoiceLaw C) (S T : Finset I) :
    C (C S ∪ C T) = C (S ∪ T) := by
  apply h.stable (union_subset_union (h.subset _) (h.subset _))
  intro i hi
  rcases mem_union.mp (h.subset _ hi) with e|e
  · exact mem_union_left _ (h.restrict subset_union_left e hi)
  exact mem_union_right _ (h.restrict subset_union_right e hi)

theorem passes_bound (size : ∀ S, (C S).card ≤ m) (k : ℕ) (S : Finset I) :
    (passes C k S).card ≤ k*m := by
  induction k generalizing S with
  | zero => simp [passes]
  | succ k ih =>
    rw [passes,follow,Nat.succ_mul,add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (size _) (ih _))

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
