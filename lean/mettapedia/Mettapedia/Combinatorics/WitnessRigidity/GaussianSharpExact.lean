import Mettapedia.Combinatorics.WitnessRigidity.GaussianSharpLaw
import Mettapedia.Combinatorics.WitnessRigidity.GaussianSharpLower

/-!
# The four-plane theorem is sharp for entries of degree zero and one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
open AddMonoidAlgebra GaussianTerm GaussianCover Matrix Finset
open scoped Classical

variable {r s t : R} {a b c : Col}

open Submodule

theorem rank : A.rank = 3 := by
  have b := Matrix.rank_submatrix_le A ![0,1,2] (![0,1,2] : Fin 3 → Col)
  rw [Matrix.rank_of_det_ne_zero (sound (r := 0) (s := 1) (t := 2) (by decide)
    (by decide)),Fintype.card_fin] at b
  let f : (Col → K) →ₗ[K] K := ∑ i, relation i • LinearMap.proj i
  have inside : span K (Set.range A.row) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa [f,LinearMap.sum_apply,A,GaussianCover.matrix] using law r
  have proper : LinearMap.ker f ≠ ⊤ := by
    intro e
    have mem : ![1,0,0,0] ∈ LinearMap.ker f := e.symm ▸ Submodule.mem_top
    exact full_support 0 (by
      simpa [f,LinearMap.sum_apply,Fin.sum_univ_succ] using LinearMap.mem_ker.mp mem)
  have p := finrank_lt proper
  rw [Module.finrank_pi,Fintype.card_fin] at p
  apply le_antisymm _ b
  rw [Matrix.rank_eq_finrank_span_row]
  exact le_trans (Submodule.finrank_mono inside) (Nat.le_of_lt_succ p)

theorem exact_four :
    A.rank = 3 ∧ Laurent.Distinct A id ∧ Laurent.Partition A 2 4 ∧
      ∀ k, Laurent.Partition A 2 k → 4 ≤ k :=
  ⟨rank,apart,GaussianCover.four data relation full_support law apart rank,
    fun _ => lower⟩

end Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
