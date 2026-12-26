import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorCycle

/-!
# The dense block and a rank criterion

The determinant of a constant matrix with a modified diagonal is
computed by the rank-one determinant lemma. The rank criterion works
over an arbitrary field, so source and target need not agree.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

variable {K : Type*} {k : ℕ}

def dense [One K] (k : ℕ) (z : K) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => if i = j then z else 1

variable [Field K]

theorem dense_factor {z : K} (nz : z ≠ 1) :
    dense k z = (z - 1) •
      (1 + replicateCol Unit (fun _ : Fin k => (z-1)⁻¹) *
        replicateRow Unit (fun _ : Fin k => (1 : K))) := by
  ext i j
  have ne := sub_ne_zero.mpr nz
  simp [dense, Matrix.one_apply, Matrix.mul_apply, mul_add, ne]
  split <;> simp

theorem dense_det {z : K} (nz : z ≠ 1) (pos : 1 ≤ k) :
    (dense k z).det = (z - 1)^(k-1) * (z + k - 1) := by
  rw [dense_factor nz, det_smul, det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (z - 1)^k = (z - 1)^(k-1) * (z - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel pos]
  rw [e, mul_assoc]
  congr 1
  have ne := sub_ne_zero.mpr nz
  rw [mul_add, mul_one, mul_comm (k : K), ← mul_assoc, mul_inv_cancel₀ ne]
  ring

theorem det_ne_of_rank {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I K} (h : A.rank = Fintype.card I) : A.det ≠ 0 := by
  have top : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact h
  have unit : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp
    (LinearMap.range_eq_top.mp top)
  exact (A.isUnit_iff_isUnit_det.mp unit).ne_zero

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
