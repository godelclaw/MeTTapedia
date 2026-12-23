import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

/-!
# A square subsystem retaining full column rank
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

open Matrix

variable {R U : Type*} [Fintype R] [Fintype U] [DecidableEq U]

theorem minor (A : Matrix R U ℝ) (h : Function.Injective A.mulVec) :
    ∃ f : U → R, Function.Injective f ∧ (A.submatrix f id).det ≠ 0 := by
  obtain ⟨V,g,hg,hs,hl⟩ := exists_linearIndependent' ℝ A.row
  let _ := Fintype.ofInjective g hg
  have hc : Fintype.card V = Fintype.card U := by
    rw [← finrank_span_eq_card hl,hs,← rank_eq_finrank_span_row,← rank_transpose]
    exact LinearIndependent.rank_matrix (mulVec_injective_iff.mp h)
  let e := Fintype.equivOfCardEq hc.symm
  refine ⟨g ∘ e,hg.comp e.injective,?_⟩
  apply isUnit_iff_ne_zero.mp
  rw [← isUnit_iff_isUnit_det,← vecMul_injective_iff_isUnit,vecMul_injective_iff]
  exact hl.comp e e.injective

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
