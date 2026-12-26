import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# A cycle with two possible transversals

For a fixed-point-free cyclic permutation, a matrix supported on
the diagonal and this permutation has a two-term determinant. We
will realize that sparse matrix by subtracting pairs of dense rows.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

variable {I K : Type*} [Fintype I] [DecidableEq I] {c : Perm I}

theorem two_choices (cyc : IsCycle c) (free : ∀ i, c i ≠ i) (p : Perm I)
    (legal : ∀ i, p i = i ∨ p i = c i) : p = 1 ∨ p = c := by
  by_cases e : ∀ i, p i = i
  · exact .inl (Equiv.ext e)
  right
  push Not at e
  obtain ⟨i,hi⟩ := e
  have move : ∀ m : ℕ, p ((c ^ m) i) = c ((c ^ m) i) := by
    intro m
    induction m with
    | zero => simpa only [pow_zero, one_apply] using (legal i).resolve_left hi
    | succ m ih =>
      rw [pow_succ', mul_apply]
      apply (legal _).resolve_left
      intro fix
      exact free _ (p.injective (fix.trans ih.symm))
  ext j
  obtain ⟨m,_,_,hm⟩ := SameCycle.exists_pow_eq c (cyc.sameCycle (free i) (free j))
  rw [← hm]
  exact move m

variable [CommRing K]

def cycleMatrix (c : Perm I) (a b : I → K) : Matrix I I K :=
  Matrix.of fun i j => if i = j then a i else if j = c i then b i else 0

theorem cycle_det (cyc : IsCycle c) (free : ∀ i, c i ≠ i) (a b : I → K) :
    (cycleMatrix c a b).det =
      (∏ i, a i) + (sign c : ℤ) * (∏ i, b i) := by
  have diff : (1 : Perm I) ≠ c := Ne.symm cyc.ne_one
  rw [← det_transpose, det_apply', Fintype.sum_eq_add 1 c diff]
  · have ne (i : I) := (free i).symm
    simp [cycleMatrix, ne]
  · intro p outside
    have forbidden : ∃ i, p i ≠ i ∧ p i ≠ c i := by
      by_contra! h
      exact (two_choices cyc free p fun i => or_iff_not_imp_left.mpr (h i)).elim
        outside.1 outside.2
    obtain ⟨i,hi,ci⟩ := forbidden
    rw [prod_eq_zero (mem_univ i), mul_zero]
    simp [cycleMatrix, hi.symm, ci]

variable {k : ℕ}

theorem rotates (size : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i :=
  mem_support.mp (by rw [support_finRotate_of_le size]; exact mem_univ i)

theorem rotation_det (size : 2 ≤ k) (even : Even k) (a b : Fin k → K) :
    (cycleMatrix (finRotate k) a b).det = (∏ i, a i) - ∏ i, b i := by
  have odd : Odd (k-1) := by
    obtain ⟨m,e⟩ := even
    exact ⟨m-1, by omega⟩
  rw [cycle_det (isCycle_finRotate_of_le size) (rotates size), sign_finRotate,
    odd.neg_one_pow]
  simp [sub_eq_add_neg]

theorem det_row_difference (D L H : Matrix I I K) :
    (fromBlocks D L D H).det = D.det * (H-L).det := by
  let T := fromBlocks (1 : Matrix I I K) 0 (-1) (1 : Matrix I I K)
  have unit : T.det = 1 := by simp [T]
  have e : T * fromBlocks D L D H = fromBlocks D L 0 (H-L) := by
    unfold T
    rw [fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  rw [← one_mul (fromBlocks D L D H).det, ← unit, ← det_mul, e, det_fromBlocks_zero₂₁]

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
