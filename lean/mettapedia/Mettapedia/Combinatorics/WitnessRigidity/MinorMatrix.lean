import Mettapedia.Combinatorics.WitnessRigidity.MinorSpace

/-!
# Assemble the affine matrix used by the transfer theorem
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

def entry (a : F) (u : Fin n → F) (v : Fin k → F) : Test (n+k) :=
  C a + (∑ j, X (axes n k (.inl j)) * C (v j)) +
    ∑ i, X (axes n k (.inr i)) * C (u i)

theorem low (I : Type) [Fintype I] (w : I → F) (j : I → Fin k) :
    (∑ i, X (j i) * C (w i) : Test k).totalDegree ≤ 1 := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

theorem low_entry (a : F) (u : Fin n → F) (v : Fin k → F) :
    (entry a u v).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_add _ _).trans (max_le (by simp) (low _ _ _))) (low _ _ _)

theorem entry_zero (a : F) (u : Fin n → F) (v : Fin k → F) :
    eval 0 (entry a u v) = a := by
  simp [entry]

theorem expand_entry (x : Point n) (a : F) (u : Fin n → F) (v : Fin k → F) :
    expandAt k x (entry a u v) =
      C (C (a + ∑ i, x i * u i) + ∑ j, X j * C (v j)) +
        ∑ i, X i * C (C (u i)) := by
  simp only [entry,map_sum,map_mul,map_add,expand_C,expand_X,Sum.elim_inl,
    Sum.elim_inr,add_mul,sum_add_distrib]
  abel

def jac (L : Square k F) (B : Fin k → Square k F) : Square k (Test k) :=
  Matrix.of fun i j => C (L i j) + ∑ t, X t * C (B t i j)

def form (A : Fin n → Square k F) (B : Fin k → Square k F) :
    Square k (Test (n+k)) :=
  Matrix.of fun i j => entry ((1 : Square k F) i j) (fun u => A u i j) (fun v => B v i j)

theorem active (A : Fin n → Square k F) (B : Fin k → Square k F) :
    (form A B).det ≠ 0 := by
  have e : (eval 0).mapMatrix (form A B) = 1 := by
    ext
    simp only [form,RingHom.mapMatrix_apply, Matrix.map_apply,Matrix.of_apply,entry_zero]
  intro z
  have a := (eval 0).map_det (form A B)
  rw [z,map_zero,e,Matrix.det_one] at a
  exact zero_ne_one a

theorem form_expand (A : Fin n → Square k F) (B : Fin k → Square k F) (x : Point n) :
    (expandAt k x).mapMatrix (form A B) = pencil (jac (1 + ∑ i, x i • A i) B) A := by
  ext i j
  simp only [form, RingHom.mapMatrix_apply,Matrix.map_apply, Matrix.of_apply,
    expand_entry,pencil,jac,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

end Mettapedia.Combinatorics.WitnessRigidity.Minor
