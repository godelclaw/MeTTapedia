import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingScale

/-!
# From the active sparse row to a permutation of letters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {K I L V : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]

abbrev Ports (I L : Type*) := (I × Bool) ⊕ L

/-- At each row index enumerate disjoint pairs of inputs and outputs,
as well as the unused inputs and outputs. A change at the latter
applies a single transposition. -/
structure Layout (I L V : Type*) where
  src : (I → Tri) → Ports I L ≃ V
  dst : (I → Tri) → Ports I L ≃ V
  x : L
  y : L
  ne : x ≠ y

def flip (b : Bool) : Perm Bool := if b then swap false true else 1

namespace Layout
variable (P : Layout I L V)

def extra (t : Bool) : Perm L := if t then swap P.x P.y else 1

def wiring (f : I → Bool) (t : Bool) : Perm (Ports I L) :=
  sumCongr (prodCongrRight (fun i => flip (f i))) (P.extra t)

def label (j : I → Tri) (f : I → Bool) (t : Bool) : Perm V :=
  (P.src j).symm.trans ((P.wiring f t).trans (P.dst j))

def board (r c : Word I) : Perm V :=
  P.label (index (source r c)) (cross (source r c) c) (change r c)

omit [Fintype I] [DecidableEq I] [Fintype L] [Fintype V] [DecidableEq V] in
theorem label_at (j : I → Tri) (f : I → Bool) (t : Bool) (h : Ports I L) :
    P.label j f t (P.src j h) = P.dst j (P.wiring f t h) := by
  simp [label]

omit [Fintype I] [DecidableEq I] [Fintype L] [Fintype V] [DecidableEq V] in
theorem wiring_inl (f : I → Bool) (t : Bool) (i : I) (a : Bool) :
    P.wiring f t (.inl (i,a)) = .inl (i,flip (f i) a) := rfl

omit [Fintype I] [DecidableEq I] [Fintype L] [Fintype V] [DecidableEq V] in
theorem wiring_inr (f : I → Bool) (t : Bool) (l : L) :
    P.wiring f t (.inr l) = .inr (P.extra t l) := rfl

def signs : Matrix (Word I) (Word I) ℚ :=
  of (fun r c => ((Perm.sign (P.board r c) : ℤ) : ℚ))

def edges (X : V → V → K) : Matrix (Word I) (Word I) K :=
  of (fun r c => ∏ i, X i (P.board r c i))

end Layout

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
