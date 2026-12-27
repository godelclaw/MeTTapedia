import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPRelabel

/-!
# All generic matrix words, including letters from incorrect rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

abbrev Letter (n : ℕ) := Fin n × Fin n

def rowSeries (F : (Fin n → Fin n) → K) (x : Fin n → Letter n) :=
  if ∀ i, (x i).1 = i then F (fun i => (x i).2) else 0

def tag (x : Fin n → Fin n) (i : Fin n) := (i,x i)

theorem correct (F : (Fin n → Fin n) → K) (x : Fin n → Fin n) :
    rowSeries F (tag x) = F x := by simp [rowSeries,tag]

def rows (M : Program K (Fin n) n) :=
  relabel M (fun _ (z : Letter n) => z.2)
    (fun k z => if z.1.val = k then 1 else 0)

def cols (M : Program K (Letter n) n) :=
  relabel M (fun k j => if h : k < n then (⟨k,h⟩,j) else (j,j)) (fun _ _ => 1)

theorem row_output (M : Program K (Fin n) n) :
    (rows M).output = rowSeries M.output := by
  ext x
  rw [rows,relabel_output,prod_boole]
  simp [rowSeries,Fin.ext_iff]

theorem col_output (M : Program K (Letter n) n) :
    (cols M).output = fun x => M.output (tag x) := by
  ext x
  rw [cols,relabel_output]
  unfold tag
  simp

theorem remove_rows {M : Program K (Letter n) n} {F : (Fin n → Fin n) → K}
    (h : M.output = rowSeries F) : (cols M).output = F := by
  rw [col_output,h]
  exact funext (correct F)

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
