import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionCells
import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsBinary

/-!
# Disjoint rectangles encoding a binary row family

Every free cell gets its own variable. In a fixed row the zero
positions share a variable, and the one positions stay equal to one.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
open Finset Matrix MvPolynomial PrimitiveRows WideMinors LaminarMinors GenericCompletion ReachableRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K}

noncomputable def tag (s : Finset (Fin r)) (D : Table r J K) (i : Fin r) (k : J) :
    Option (Labels r J) :=
  if i ∈ s then if D i k = 0 then some (i,none) else none else some (i,some k)

def tiles (s : Finset (Fin r)) (D : Table r J K) (p : Labels r J) : Set (Fin r × J) :=
  {z | tag s D z.1 z.2 = some p}

theorem apart (s : Finset (Fin r)) (D : Table r J K) :
    Pairwise (fun i j => Disjoint (tiles s D i) (tiles s D j)) := by
  intro i j ne
  exact Set.disjoint_left.mpr fun _ hi hj => ne (Option.some.inj (Eq.trans (Eq.symm hi) hj))

theorem laminar (s : Finset (Fin r)) (D : Table r J K) : Laminar (tiles s D) := by
  intro i j
  by_cases eq : i = j
  · subst j; exact .inr (.inl Set.Subset.rfl)
  exact .inl (apart s D eq)

theorem rectangles (s : Finset (Fin r)) (D : Table r J K) : Rectangles (tiles s D) := by
  rintro ⟨i,k⟩
  refine ⟨{i},{l | tag s D i l = some (i,k)},?_⟩
  ext ⟨m,l⟩
  by_cases eq : m = i
  · subst m; simp [tiles]
  by_cases hm : m ∈ s <;> by_cases hz : D m l = 0 <;> simp [tiles,tag,eq,hm,hz]

variable [Fintype J]

noncomputable def model (s : Finset (Fin r)) (D : Table r J K) :=
  board K (tiles s D)

theorem entry (s : Finset (Fin r)) (D : Table r J K) (i : Fin r) (k : J) :
    model s D i k = (tag s D i k).elim 1 X := by
  change (∏ p ∈ through (tiles s D) (i,k), X p) = _
  cases h : tag s D i k with
  | none =>
    have e : through (tiles s D) (i,k) = ∅ := by
      ext p; simp [through_iff,tiles,h]
    simp [e]
  | some p =>
    have e : through (tiles s D) (i,k) = {p} := by
      ext q; simp [through_iff,tiles,h,eq_comm]
    simp [e]

theorem fixed {i : Fin r} (hi : i ∈ s) (k : J) :
    model s D i k = if D i k = 0 then X (i,none) else 1 := by
  rw [entry,tag,ite_eq_left hi]
  split <;> rfl

theorem free {i : Fin r} (hi : i ∉ s) (k : J) :
    model s D i k = X (i,some k) := by
  simp [entry,tag,hi]

end Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
