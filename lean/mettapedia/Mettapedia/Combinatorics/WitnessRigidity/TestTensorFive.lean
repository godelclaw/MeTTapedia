import Mettapedia.Combinatorics.WitnessRigidity.TestTensorTriple

/-!
# Five letters and a target of determinant eight
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TestTensor
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V Y T W X : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y] [Fintype T] [Fintype W] [Fintype X]
open scoped Kronecker
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

open SubsetTest ResidualKernel

def mask : Fin 3 → Fin 5 → ℤ :=
  ![![1,1,1,0,0],![1,1,0,1,0],![1,1,0,0,1]]

def five : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,1,1,1,1;
     1,0,1,1,1;
     1,1,0,2,2;
     1,1,2,0,2;
     1,1,2,2,0]

def dual : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-3,-1,1,1,1;
    -1,-3,1,1,1;
     1,1,-1,0,0;
     1,1,0,-1,0;
     1,1,0,0,-1]

theorem cells : (matrix 1 mask).submatrix single single = five := by
  ext i j
  rw [submatrix_apply,as_triple]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem certificate : dual * five = 2 • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem full (odd : (2 : K) ≠ 0) : (five.map (Int.castRingHom K)).rank = 5 := by
  let f := Int.castRingHom K
  have two : (2 • (1 : Matrix (Fin 5) (Fin 5) ℤ)).map f =
      (2 : K) • (1 : Matrix (Fin 5) (Fin 5) K) := by
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
    by_cases h : i = j <;> simp [Matrix.one_apply,f,h]
  have low := rank_mul_le_right (dual.map f) (five.map f)
  rw [← Matrix.map_mul,certificate,two,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero odd),rank_one,Fintype.card_fin] at low
  exact le_antisymm ((rank_le_card_width _).trans_eq (Fintype.card_fin 5)) low

theorem test_five (odd : (2 : K) ≠ 0) : Has K 5 5 2 := by
  let e : Frame (Fin 5) 1 3 := Fintype.equivOfCardEq (by simp [Pair])
  let B := fun i j => Int.castRingHom K (mask i j)
  refine ⟨Slice (Fin 5) 1,inferInstance,fun I J p =>
    weight e K I J p * product (pad e B) p,?_,weighted e (pad e B)⟩
  rw [identification]
  have low := rank_submatrix_le (matrix 1 mask |>.map (Int.castRingHom K)) single single
  rw [submatrix_map,cells,full odd,map_matrix] at low
  exact low

theorem blocks (odd : (2 : K) ≠ 0) {n s : ℕ} (size : 5*s ≤ n)
    (h : Border T (signValue K (Y := Fin n))) : 5^s ≤ Fintype.card T * 2^s :=
  (test_five odd).power_bound s size h

end Mettapedia.Combinatorics.WitnessRigidity.TestTensor
