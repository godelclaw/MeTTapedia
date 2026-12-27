import Mettapedia.Combinatorics.WitnessRigidity.SignProductIdentity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Measuring a local span on the permutation group
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

open Matrix Module Submodule

noncomputable def localRank (A : I → Weights) (j : Fin 4) :=
  finrank ℚ (span ℚ (Set.range fun m => weight (block (A m) j)))

def rows (A : I → Weights) (j : Fin 4) : Matrix I (Fin 6) ℚ :=
  Matrix.of (localWord A j)

theorem localRank_eq (A : I → Weights) (j : Fin 4) :
    localRank A j = (rows A j).rank := by
  let M : Matrix I Perm ℚ := Matrix.of fun m => weight (block (A m) j)
  let e := Equiv.ofBijective order order_bijective
  have eq : rows A j = M.submatrix id e := by
    ext i k
    exact (order_weight _ _).symm
  have eq' : M = (rows A j).submatrix id e.symm := by
    rw [eq]
    ext i k
    simp
  change finrank ℚ (span ℚ (Set.range M.row)) = _
  rw [← rank_eq_finrank_span_row]
  exact le_antisymm (by rw [eq']; exact rank_submatrix_le _ _ _)
    (by rw [eq]; exact rank_submatrix_le _ _ _)

theorem upper {n : ℕ} (b : Fin n → Word) {j : Fin 4}
    (terms : ∀ i, word (pattern i j) ∈ span ℚ (Set.range b)) :
    localRank exampleMatrix j ≤ n := by
  rw [localRank_eq,rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) ((finrank_range_le_card b).trans (by simp))
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  change localWord exampleMatrix j i ∈ _
  rw [read_matrix]
  exact smul_mem _ _ (terms i)

theorem minor {n : ℕ} {j : Fin 4} (r : Fin n → Fin 9) (c : Fin n → Fin 6)
    (ne : ((rows exampleMatrix j).submatrix r c).det ≠ 0) :
    n ≤ localRank exampleMatrix j := by
  rw [localRank_eq]
  have low := rank_submatrix_le (rows exampleMatrix j) r c
  rwa [rank_of_det_ne_zero ne,Fintype.card_fin] at low

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
