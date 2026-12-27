import Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpaceShear

/-!
# Copying the anchor except at one coordinate per fixed row

All variables still have disjoint support, a set of rows times
a single column. They are indexed by the original free cells.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion AssignmentTrace BinaryRealization LaminarMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable {s : Finset (Fin r)} {h : Fin r} {k : s → J}

noncomputable def source (s : Finset (Fin r)) (h : Fin r) (k : s → J)
    (i : Fin r) (l : J) : Option (Labels r J) :=
  if hi : i ∈ s then
    if l = k ⟨i,hi⟩ then none else some (h,some l)
  else some (i,some l)

def copies (s : Finset (Fin r)) (h : Fin r) (k : s → J) (p : Labels r J) :
    Set (Fin r × J) := {z | source s h k z.1 z.2 = some p}

theorem apart (s : Finset (Fin r)) (h : Fin r) (k : s → J) :
    Pairwise (fun i j => Disjoint (copies s h k i) (copies s h k j)) := by
  intro i j ne
  exact Set.disjoint_left.mpr fun _ hi hj => ne (Option.some.inj (Eq.trans (Eq.symm hi) hj))

theorem laminar (s : Finset (Fin r)) (h : Fin r) (k : s → J) : Laminar (copies s h k) := by
  intro i j
  by_cases eq : i = j
  · subst j; exact .inr (.inl Set.Subset.rfl)
  exact .inl (CoordinateSpace.apart s h k eq)

theorem rectangles (s : Finset (Fin r)) (h : Fin r) (k : s → J) : Rectangles (copies s h k) := by
  rintro ⟨i,_ | l⟩
  · refine ⟨∅,∅,?_⟩
    ext ⟨t,m⟩
    by_cases ht : t ∈ s
    · by_cases eq : m = k ⟨t,ht⟩ <;> simp [copies,source,ht,eq]
    simp [copies,source,ht]
  refine ⟨{t | source s h k t l = some (i,some l)},{l},?_⟩
  ext ⟨t,m⟩
  by_cases eq : m = l
  · subst m; simp [copies]
  by_cases ht : t ∈ s
  · by_cases hm : m = k ⟨t,ht⟩
    · subst m; simp [copies,source,ht,eq]
    simp [copies,source,ht,eq,hm]
  simp [copies,source,ht,eq]

variable [Field K] [Fintype J]

theorem entry (K : Type*) [Field K] (s : Finset (Fin r)) (h : Fin r) (k : s → J)
    (i : Fin r) (l : J) :
    board K (copies s h k) i l = (source s h k i l).elim 1 X := by
  change (∏ p ∈ through (copies s h k) (i,l), X p) = _
  cases e : source s h k i l with
  | none =>
    have eq : through (copies s h k) (i,l) = ∅ := by
      ext p; simp [through_iff,copies,e]
    simp [eq]
  | some p =>
    have eq : through (copies s h k) (i,l) = {p} := by
      ext q; simp [through_iff,copies,e,eq_comm]
    simp [eq]

end Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
