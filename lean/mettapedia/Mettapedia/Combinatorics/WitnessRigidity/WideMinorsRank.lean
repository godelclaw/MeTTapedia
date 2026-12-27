import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsLists

/-!
# The full row rank condition in the fraction field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

variable [Fintype J]

theorem large_iff_rank [Field K] {M : Table r J K} : Large M ↔ M.rank = r := by
  constructor
  · rintro ⟨j,hj⟩
    have low := M.rank_submatrix_le id j
    rw [rank_of_det_ne_zero (show (M.submatrix id j).det ≠ 0 from hj), Fintype.card_fin] at low
    exact le_antisymm (by simpa using M.rank_le_card_height) low
  intro eq
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent K (Set.range M.col)
  have fs : s.Finite := (Set.finite_range M.col).subset sub
  let _ := fs.fintype
  have card : Fintype.card s = r := by
    rw [← finrank_span_eq_card li,Subtype.range_coe,sp,← rank_eq_finrank_span_cols,eq]
  let e := (Fintype.equivFinOfCardEq card).symm
  choose c hc using fun i : Fin r => sub (e i).property
  have same : (M.submatrix id c).col = (fun x : s => x.val) ∘ e := by
    funext j
    exact hc j
  refine ⟨c,?_⟩
  rw [minors,← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← linearIndependent_cols_iff_isUnit,same]
  exact li.comp _ e.injective

theorem large_field [CommRing R] [IsDomain R] (F : Type*) [Field F] [Algebra R F]
    [IsFractionRing R F] {A : Table r J R} :
    Large A ↔ (A.map (algebraMap R F)).rank = r := by
  rw [← large_iff_rank]
  unfold Large
  have inj := IsFractionRing.injective R F
  exact exists_congr fun j => by
    rw [← map_minors, ← map_zero (algebraMap R F), inj.ne_iff]

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
