import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank certificates for ordered prices

The relation only prescribes the zero pattern, leaving a free choice of
field and nonzero weights. Any factorization of one such matrix through
a small index bounds the number of indispensable rows.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
open Matrix Priced Finset

variable {W X K I P : Type*} {R : W → X → Prop} {t : Finset W} {n : ℕ}

def Fits [Zero K] (R : W → X → Prop) (A : Matrix W X K) :=
  ∀ i j, A i j ≠ 0 ↔ R i j

section Field
variable [Field K] [Fintype X] {A : Matrix W X K}

/-- Above the diagonal, a nonzero entry would contradict privacy at the
column's price. Any diagonal weights survive the triangular determinant. -/
theorem rank_lower (fit : Fits R A) (h : Triangular R t n) : n ≤ A.rank := by
  obtain ⟨w, x, pat⟩ := h
  have tri : (A.submatrix w x).IsLowerTriangular := by
    intro i j e
    change i < j at e
    by_contra nz
    exact e.ne (pat.2.2.2 i j e.le ((fit _ _).mp nz))
  have det : (A.submatrix w x).det ≠ 0 := by
    rw [det_of_isLowerTriangular _ tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (fit _ _).mpr (pat.2.2.1 i)
  have low := rank_submatrix_le A w x
  rwa [rank_of_det_ne_zero det, Fintype.card_fin] at low

theorem ordered_bound [LinearOrder P] (fit : Fits R A) (p : W → P) :
    width R (fixed p) t ≤ A.rank :=
  rank_lower fit (triangular_of_le (p := p) (t := t) le_rfl)

theorem factor_bound [Fintype I] (fit : Fits R A) (U : Matrix W I K) (V : Matrix I X K)
    (eq : U * V = A) (h : Triangular R t n) : n ≤ Fintype.card I := by
  have b := rank_lower fit h
  rw [← eq] at b
  exact b.trans ((rank_mul_le_left U V).trans (rank_le_card_width U))

end Field
end Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
