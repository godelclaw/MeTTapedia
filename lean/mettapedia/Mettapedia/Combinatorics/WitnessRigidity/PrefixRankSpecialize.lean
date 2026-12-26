import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankRows
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Specialization cannot increase rank

The entries live in a common ring. We compare an injective embedding
into a field against an arbitrary map to a second field. The argument
only needs regularity of the output matrix.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

variable {A B R K L : Type*} [Fintype A] [Fintype B] [CommRing R] [Field K] [Field L]

theorem minor (M : Matrix A B K) :
    ∃ (r : Fin M.rank → A) (c : Fin M.rank → B), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r,_,span,_⟩ := row_selection M
  let N := (M.submatrix r id)ᵀ
  have rank : N.rank = M.rank := by
    unfold N
    rw [rank_transpose, rank_eq_finrank_span_row]
    exact (congrArg (fun U : Submodule K (B → K) => Module.finrank K U) span).trans
      M.rank_eq_finrank_span_row.symm
  obtain ⟨c,_,_,ind⟩ := row_selection N
  let e := Fintype.equivOfCardEq (α := Fin M.rank) (β := Fin N.rank) (by simp [rank])
  refine ⟨r,c ∘ e,?_⟩
  rw [← det_transpose, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← vecMul_injective_iff_isUnit, vecMul_injective_iff]
  exact ind.comp e e.injective

theorem specialize (M : Matrix A B R) (i : R →+* L) (inj : Function.Injective i)
    (v : R →+* K) : (M.map v).rank ≤ (M.map i).rank := by
  obtain ⟨r,c,det⟩ := minor (M.map v)
  have nz : ((M.map i).submatrix r c).det ≠ 0 := by
    intro e
    have low : (M.submatrix r c).det = 0 := by
      apply inj
      rw [i.map_det, map_zero]
      exact e
    apply det
    have h := v.map_det (M.submatrix r c)
    rw [low,map_zero] at h
    exact h.symm
  have le := rank_submatrix_le (M.map i) r c
  rwa [rank_of_det_ne_zero nz, Fintype.card_fin] at le

theorem polynomial (A : Matrix A B (Polynomial K)) (w : ℕ)
    (small : (A.map (algebraMap (Polynomial K) (RatFunc K))).rank ≤ w) :
    (A.map (Polynomial.eval 0)).rank ≤ w :=
  (specialize A _ (IsFractionRing.injective _ (RatFunc K)) (Polynomial.evalRingHom 0)).trans small

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
