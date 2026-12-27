import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankBorder
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# From determinant formulas for the permanent to edge-product expansions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K V T : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype T]

open Equiv

def Formula (A : T → Matrix V V K) (c : T → K) :=
  ∀ M : Matrix V V K, permanent M = ∑ i, c i * det (A i ⊙ M)

def point (K : Type*) [Field K] (p : Perm V) : Matrix V V K :=
  of (fun i j => if i = p j then 1 else 0)

theorem signs_square (p : Perm V) : signValue K p * signValue K p = 1 := by
  have e := congrArg (fun x : ℤˣ => (x : ℤ)) (Int.units_sq (Perm.sign p))
  simp only [sq,Units.val_mul,Units.val_one] at e
  unfold signValue
  rw [← Int.cast_mul,e,Int.cast_one]

theorem point_off {p q : Perm V} (ne : q ≠ p) :
    (∏ j, point K p (q j) j) = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt Equiv.ext ne)
  exact Finset.prod_eq_zero (mem_univ j) (by simp [point,hj])

theorem point_perm (p : Perm V) : permanent (point K p) = 1 := by
  rw [permanent,sum_eq_single_of_mem p (mem_univ _) (fun q _ ne => point_off ne)]
  simp [point]

theorem point_det (A : Matrix V V K) (p : Perm V) :
    det (A ⊙ point K p) = signValue K p * product (fun i j => A j i) p := by
  rw [det_apply',sum_eq_single_of_mem p (mem_univ _)]
  · simp [signValue,product,point]
  intro q _ ne
  simp only [hadamard_apply,Finset.prod_mul_distrib,point_off ne,mul_zero]

theorem formula_iff (A : T → Matrix V V K) (c : T → K) :
    Formula A c ↔ Expansion (signValue K) (fun i a b => A i b a) c := by
  constructor
  · intro h p
    have e := h (point K p)
    simp only [point_perm,point_det] at e
    calc
      signValue K p = signValue K p * 1 := (mul_one _).symm
      _ = _ := by
        rw [e,Finset.mul_sum]
        refine sum_congr rfl (fun i _ => ?_)
        rw [mul_left_comm,← mul_assoc (signValue K p),signs_square,one_mul]
  intro h M
  simp only [permanent,det_apply',hadamard_apply,Finset.prod_mul_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset T))]
  refine sum_congr rfl (fun p _ => ?_)
  have eq := congrArg (fun z => z * (signValue K p * ∏ j, M (p j) j)) (h p)
  rw [← mul_assoc,signs_square,one_mul,Finset.sum_mul] at eq
  refine eq.trans (sum_congr rfl (fun i _ => ?_))
  unfold signValue product
  ring

theorem Formula.lower {k n : ℕ} {A : T → Matrix (Fin n) (Fin n) K} {c : T → K}
    (h : Formula A c) (odd : (2 : K) ≠ 0) (two : 2*k+2 ≤ n) (count : 5*k ≤ 2*n) :
    3^k ≤ Fintype.card T * 2^k :=
  ((formula_iff _ _).mp h).lower odd (construct two count)

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
