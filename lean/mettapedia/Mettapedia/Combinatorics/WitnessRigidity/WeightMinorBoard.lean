import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorBlock

/-!
# A single dense array encoding all disjoint subset comparisons

A variable is either the common factor or one of the k points.
A finite set denotes the product of those variables, with no repeats.
Each selected square uses all columns and two rows per point.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

abbrev Var (k : ℕ) := Option (Fin k)
abbrev Choice := Option Bool
abbrev Slot (k : ℕ) := Fin k × Choice
abbrev Row (k : ℕ) := Slot k ⊕ Slot k
abbrev Col (k : ℕ) := Fin k ⊕ Fin k

variable {k : ℕ} {K : Type*}

def branch (high : Bool) (i : Fin k) (s : Choice) (b : Bool) : Finset (Var k) :=
  let v : Finset (Var k) := if s = some b then {some i} else ∅
  if high then insert none v else v

def strip (k : ℕ) (high : Bool) : Matrix (Slot k) (Fin k) (Finset (Var k)) :=
  Matrix.of fun r j =>
    if r.1 = j then branch high r.1 r.2 true
    else if j = finRotate k r.1 then branch high r.1 r.2 false
    else ∅

def board (k : ℕ) : Matrix (Row k) (Col k) (Finset (Var k)) :=
  let D : Matrix (Slot k) (Fin k) (Finset (Var k)) :=
    Matrix.of fun r j => if r.1 = j then {none} else ∅
  fromBlocks D (strip k false) D (strip k true)

theorem sizes (k : ℕ) :
    Fintype.card (Row k) = 6*k ∧ Fintype.card (Col k) = 2*k ∧
    Fintype.card (Var k) = k+1 := by
  simp [Row, Col, Slot, Choice, Var]
  omega

theorem degree (r : Row k) (c : Col k) : #(board k r c) ≤ 2 := by
  cases r <;> cases c <;>
    simp [board, strip, branch] <;> split_ifs <;> simp

def evaluate [CommMonoid K] (x : Var k → K) : Matrix (Row k) (Col k) K :=
  (board k).map fun s => ∏ i ∈ s, x i

def select (s : Fin k → Choice) : Col k → Row k :=
  Sum.map (fun i => (i,s i)) (fun i => (i,s i))

theorem selected_injective (s : Fin k → Choice) : Function.Injective (select s) := by
  intro i j
  cases i <;> cases j <;> simp [select]
  all_goals grind

variable [CommRing K]

def picked (x : Var k → K) (s : Fin k → Choice) (b : Bool) (i : Fin k) : K :=
  if s i = some b then x (some i) else 1

def side (x : Var k → K) (s : Fin k → Choice) (high : Bool) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => ∏ u ∈ strip k high (i,s i) j, x u

theorem selected (x : Var k → K) (s : Fin k → Choice) :
    (evaluate x).submatrix (select s) id =
    fromBlocks (dense k (x none)) (side x s false) (dense k (x none)) (side x s true) := by
  ext i j
  cases i <;> cases j <;> simp [evaluate, board, select, side, dense] <;> split <;> simp

theorem side_diff (x : Var k → K) (s : Fin k → Choice) :
    side x s true - side x s false =
      (x none - 1) • cycleMatrix (finRotate k) (picked x s true) (picked x s false) := by
  ext i j
  simp [side, strip, branch, cycleMatrix, picked]
  split_ifs <;> simp <;> ring

theorem selected_det (size : 2 ≤ k) (even : Even k) (x : Var k → K)
    (s : Fin k → Choice) :
    ((evaluate x).submatrix (select s) id).det =
      (dense k (x none)).det * ((x none - 1)^k *
        ((∏ i, picked x s true i) - ∏ i, picked x s false i)) := by
  rw [selected, det_row_difference, side_diff, det_smul, rotation_det size even,
    Fintype.card_fin]

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
