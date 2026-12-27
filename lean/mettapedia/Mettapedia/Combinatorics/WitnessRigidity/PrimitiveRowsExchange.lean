import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsCofactor

/-!
# Exchange of rows in a codimension-one presentation

Cramer's rule with no divisions. A replacement preserving the same
nonzero kernel vector preserves every constant relation on that vector.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

variable [CommRing R] {A : ArrayM r R} {h : Row r R}

def Kills (A : ArrayM r R) (h : Row r R) := ∀ i, A i ⬝ᵥ h = 0

theorem kills_self (A : ArrayM r R) : Kills A (cof A) := annihilates A

theorem row_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I R) (v : I → R) :
    ∑ i, (M.updateRow i v).det • M i = M.det • v := by
  have eq := Matrix.mulVec_cramer Mᵀ v
  rwa [mulVec_transpose, vecMul_eq_sum, det_transpose,
    show (Mᵀ.cramer v) = (fun i => (M.updateRow i v).det) from
      funext (cramer_transpose_apply M v)] at eq

theorem Kills.identity (ha : Kills A h) (x y : Row r R) :
    (x ⬝ᵥ cof A) * (y ⬝ᵥ h) = (y ⬝ᵥ cof A) * (x ⬝ᵥ h) := by
  have e := congrArg (fun u => u ⬝ᵥ h) (row_expansion (border A x) y)
  rw [sum_dotProduct] at e
  simp only [smul_dotProduct, smul_eq_mul, Fin.sum_univ_succ,
    update_zero, border_zero, border_succ, evaluate, ha _, mul_zero, sum_const_zero,
    add_zero] at e
  exact e.symm

theorem Kills.cross (ha : Kills A h) (i j : Fin (r+1)) :
    cof A i * h j = cof A j * h i := by
  simpa using ha.identity (Pi.single i 1) (Pi.single j 1)

theorem Kills.update (ha : Kills A h) {v : Row r R} (hv : v ⬝ᵥ h = 0) (i : Fin r) :
    Kills (A.updateRow i v) h := by
  intro j
  by_cases e : j = i
  · subst j; simpa using hv
  · simpa [e] using ha j

theorem Full.transfer [IsDomain R] (full : Full A) (ha : Kills A h) {v : Row r R}
    (zero : (border A v).det = 0) : v ⬝ᵥ h = 0 := by
  obtain ⟨i,hi⟩ := full
  have e := ha.identity (Pi.single i 1) v
  rw [evaluate] at zero
  simp only [zero, single_dotProduct, one_mul, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hi

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
