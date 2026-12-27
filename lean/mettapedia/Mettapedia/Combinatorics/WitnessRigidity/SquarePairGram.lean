import Mettapedia.Combinatorics.WitnessRigidity.SquarePairDegree

/-!
# A rank certificate by changing the test vectors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

variable {W : Type*} [Fintype W]

omit [DecidableEq V] [Fintype W] in
theorem apply_gram (C : Matrix W V K) (M : Matrix V V K) (m : V → A) (R u : A)
    (h : ∀ i j, m i * m j * R = M i j • u) (i j : W) :
    (∑ s, C i s • m s) * (∑ r, C j r • m r) * R =
      (C * M * Cᵀ) i j • u := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_smul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,h,
    smul_smul,smul_smul,mul_right_comm]

theorem gram {x : V → A} (hz : ∀ i, x i ^ 2 = 0)
    (n : Fintype.card V = 2 * t + Fintype.card D) (B : D → V → K)
    (w : W → A) (hw : ∀ i, w i ∈ piece K x t) :
    ∃ P : Matrix W W K, P.rank ≤ (matrix t B).rank ∧
      ∀ i j, w i * w j * (∏ d, form x (B d)) = P i j • (∏ v, x v) := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hw i)
  let C := Matrix.of c
  refine ⟨C * matrix t B * Cᵀ,(rank_mul_le_left _ _).trans (rank_mul_le_right _ _),
    fun i j => ?_⟩
  rw [← hc i,← hc j]
  exact apply_gram C (matrix t B) (fun s => word x s.val) _ _ (full hz n B) i j

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
