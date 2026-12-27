import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorEntry

/-!
# Integer certificates with a power of two as common denominator
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

abbrev Table := ℕ → ℕ → ℤ

/-- Biased base-512 digits in row-major order, least significant first. -/
def table (n z : ℕ) : Table := fun i j => ((z / 512^(i*n+j) % 512 : ℕ) : ℤ) - 256

def mat (r : ℕ) (a : Table) : Matrix (Fin r) (Fin r) ℤ :=
  of (fun i j => a i.val j.val)

def dot (a b : Table) (i j : ℕ) : ℕ → ℤ
  | 0 => 0
  | m+1 => dot a b i j m + a i m * b m j

theorem dot_sum (a b : Table) (i j m : ℕ) :
    dot a b i j m = ∑ k : Fin m, a i k.val * b k.val j := by
  rw [Fin.sum_univ_eq_sum_range (fun k => a i k * b k j)]
  induction m with
  | zero => simp [dot]
  | succ m ih => rw [dot,ih,sum_range_succ]

def inverse (r k : ℕ) (a b : Table) : Bool :=
  (List.finRange r).all fun i => (List.finRange r).all fun j =>
    decide (dot a b i.val j.val r = if i.val = j.val then 2^k else 0)

theorem product (a b : Table) (k : ℕ) (h : inverse r k a b) :
    mat r a * mat r b = (2^k : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  ext i j
  have e := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp))
  rw [dot_sum] at e
  rw [Matrix.mul_apply,mat,mat]
  simp only [of_apply,e,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Fin.val_inj]
  split <;> simp

theorem sufficient (a b : Table) (k : ℕ) (h : inverse r k a b) (odd : (2 : K) ≠ 0) :
    r ≤ ((mat r b).map (Int.castRingHom K)).rank := by
  let f := Int.castRingHom K
  have eq : ((2^k : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)).map f =
      (2^k : K) • (1 : Matrix (Fin r) (Fin r) K) := by
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
    by_cases ne : i = j <;> simp [Matrix.one_apply,f,ne,smul_eq_mul]
  have low := rank_mul_le_right ((mat r a).map f) ((mat r b).map f)
  rw [← Matrix.map_mul,product a b k h,eq,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ odd)),rank_one,Fintype.card_fin] at low
  exact low

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
