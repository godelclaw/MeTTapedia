import Mettapedia.Combinatorics.WitnessRigidity.TestTensorExtension

/-!
# Complementary permanents with three residual rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TestTensor
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V Y T W X : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y] [Fintype T] [Fintype W] [Fintype X]
open scoped Kronecker
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

open SubsetTest ResidualKernel

def lists (V : Type*) : (V × V × V) ≃ (Fin 3 → V) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

def single (i : V) : Slice V 1 := ⟨{i},card_singleton _⟩

def good (i j x y z : V) :=
  i ≠ j ∧ x ≠ i ∧ x ≠ j ∧ y ≠ i ∧ y ≠ j ∧ z ≠ i ∧ z ≠ j ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

omit [Fintype V] [DecidableEq V] in
theorem valid (i j x y z : V) :
    Allowed (single i).val (single j).val ![x,y,z] ↔ good i j x y z := by
  simp only [Allowed,single,disjoint_singleton,Function.Injective,Fin.forall_fin_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mem_singleton,good]
  simp
  grind

local instance den (i j x y z : V) :
    Decidable (good i j x y z) := by unfold good; infer_instance

def triple (B : Fin 3 → V → ℤ) (i j : V) :=
  ∑ x, ∑ y, ∑ z, if good i j x y z then B 0 x * B 1 y * B 2 z else 0

theorem as_triple (B : Fin 3 → V → ℤ) (i j : V) :
    matrix 1 B (single i) (single j) = triple B i j := by
  rw [matrix,of_apply,← (lists V).sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fin.prod_univ_three,triple]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  have eq : lists V (x,y,z) = ![x,y,z] := rfl
  rw [eq]
  simp only [valid]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.TestTensor
