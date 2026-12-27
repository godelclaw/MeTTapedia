import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceNecessary

/-!
# Rank after subtracting one anchor row

Each row becomes a nonzero multiple of a specified target row.
The comparison uses only multiplication by matrices over the ring.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion AssignmentTrace BinaryRealization LaminarMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable {R : Type*} [CommRing R] [IsDomain R]
  {A B : Table r J R} {h : Fin r} {c d : Fin r → R}

def Shear (A B : Table r J R) (h : Fin r) (c d : Fin r → R) :=
  ∀ i, A i - c i • A h = d i • B i

theorem Shear.sub (f : Shear A B h c d) (ne : ∀ i, d i ≠ 0) : Within B A := by
  intro i j
  have eq : (A i ∘ j) - c i • (A h ∘ j) = d i • (B i ∘ j) :=
    congrArg (fun w : J → R => w ∘ j) (f i)
  rw [← mul_eq_zero_iff_left (ne i),← smul_eq_mul,← smul_dotProduct,← eq,sub_dotProduct,
    smul_dotProduct,WideMinors.reflexive A i j,WideMinors.reflexive A h j,smul_zero,sub_zero]

theorem Shear.large (f : Shear A B h c d) (ne : ∀ i, d i ≠ 0) (big : Large B) :
    Large A := by
  let T : Matrix (Fin r) (Fin r) R :=
    1 - Matrix.of (fun i l => if l = h then c i else 0)
  have eq : T * A = Matrix.diagonal d * B := by
    unfold T
    rw [Matrix.sub_mul,Matrix.one_mul]
    apply Matrix.ext
    intro i k
    simpa [Matrix.mul_apply,Matrix.diagonal,ite_mul] using congrFun (f i) k
  obtain ⟨j,hj⟩ := big
  refine ⟨j,fun zero => ?_⟩
  have test := congrArg (fun M : Table r J R => (M.submatrix id j).det) eq
  change ((T*A).submatrix id j).det = ((Matrix.diagonal d * B).submatrix id j).det at test
  rw [Matrix.submatrix_mul T A id id j Function.bijective_id,
    Matrix.submatrix_mul (Matrix.diagonal d) B id id j Function.bijective_id,
    submatrix_id_id,submatrix_id_id,det_mul,det_mul,det_diagonal] at test
  change T.det * minors A j = (∏ i, d i) * minors B j at test
  rw [zero,mul_zero] at test
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => ne i)) hj test.symm

end Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
