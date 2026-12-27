import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingTensor

/-!
# The six sparse rows of the shared-pair construction of lv1xx
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

variable {K I W X Y : Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev Row := Fin 6
abbrev Tri := Fin 3

/-- Zero is a hole. One uses the straight matching, two the crossed one. -/
def cell : Matrix Row Row ℕ :=
  !![1,0,2,2,0,0;
     1,1,0,2,0,0;
     0,0,1,0,2,2;
     0,0,1,1,0,2;
     2,2,0,0,1,0;
     0,2,0,0,1,1]

def block : Row → Tri := ![0,0,1,1,2,2]

def next : Tri → Tri := ![1,2,0]

def mate : Row → Row := ![5,2,1,4,3,0]

def anchor : Row → Row := ![0,1,1,3,3,0]

def pick (i j : Row) : Row := if cell i j = 0 then mate i else i

def seed {F : Type*} [Zero F] [One F] (s : F) : Matrix Row Row F :=
  of (fun i j => if cell i j = 0 then 0 else if cell i j = 2 then s else 1)

theorem location : ∀ i j, cell i j ≠ 0 →
    block j = if cell i j = 2 then next (block i) else block i := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem anchor_anchor : ∀ i, anchor (anchor i) = anchor i := by decide +kernel

theorem pick_mem : ∀ i j, anchor (pick i j) = anchor i ∧ cell (pick i j) j ≠ 0 := by
  decide +kernel

theorem unique_pick : ∀ i j v, anchor v = anchor i → cell v j ≠ 0 → pick i j = v := by
  decide +kernel

theorem seed_apply {F : Type*} [Zero F] [One F] (s : F) (i j : Row) :
    seed s i j = if cell i j = 0 then 0 else if cell i j = 2 then s else 1 := rfl

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
