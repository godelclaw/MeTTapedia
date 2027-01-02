import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Actual row representatives for linear observations

Retain rows from the matrix itself, padding by repeated rows when the
target width exceeds the rank. Every subsequent cut of those rows will
be a submatrix of an original cut.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

variable {A B K : Type*} [Fintype A] [Fintype B] [Field K]

theorem row_selection (M : Matrix A B K) :
    ∃ r : Fin M.rank → A, Function.Injective r ∧
      Submodule.span K (Set.range (M.row ∘ r)) = Submodule.span K (Set.range M.row) ∧
      LinearIndependent K (M.row ∘ r) := by
  obtain ⟨V,g,hg,hs,hl⟩ := exists_linearIndependent' K M.row
  let _ := Fintype.ofInjective g hg
  have hc : Fintype.card V = M.rank := by
    rw [← finrank_span_eq_card hl,hs,← rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq ((Fintype.card_fin M.rank).trans hc.symm)
  refine ⟨g ∘ e,hg.comp e.injective,?_,hl.comp e e.injective⟩
  rw [← Function.comp_assoc, e.surjective.range_comp, hs]

theorem factor [Nonempty A] {M : Matrix A B K} {w : ℕ} (size : M.rank ≤ w) :
    ∃ (r : Fin w → A) (L : Matrix A (Fin w) K), M = L * M.submatrix r id := by
  obtain ⟨s,_,span,_⟩ := row_selection M
  let e := Fin.castLEEmb size
  let r := Function.extend e s (fun _ => Classical.arbitrary A)
  have covers : Set.range (M.row ∘ s) ⊆ Set.range (M.row ∘ r) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨e i, congrArg M.row (e.injective.extend_apply s _ i)⟩
  have rows (a : A) : M.row a ∈ Submodule.span K (Set.range (M.row ∘ r)) := by
    apply Submodule.span_mono covers
    rw [span]
    exact Submodule.subset_span ⟨a,rfl⟩
  choose L eq using fun a => (Submodule.mem_span_range_iff_exists_fun K).mp (rows a)
  refine ⟨r,Matrix.of L,?_⟩
  ext a b
  simpa [Matrix.mul_apply] using (congrFun (eq a) b).symm

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
