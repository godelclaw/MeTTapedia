import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingExact
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsRank

/-!
# Rank transfer along any ring specialization of the entries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K F R W X : Type*} [Field K] [Field F] [CommRing R]
  [Fintype W] [Fintype X]

theorem row_basis (A : Matrix W X K) :
    ∃ r : Fin A.rank → W, (A.submatrix r id).rank = A.rank := by
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent K (Set.range A.row)
  have fs : s.Finite := (Set.finite_range A.row).subset sub
  let _ := fs.fintype
  have card : Fintype.card s = A.rank := by
    rw [← finrank_span_eq_card li,Subtype.range_coe,sp,← rank_eq_finrank_span_row]
  let e := (Fintype.equivFinOfCardEq card).symm
  choose r hr using fun i : Fin A.rank => sub (e i).property
  have same : (A.submatrix r id).row = (fun x : s => x.val) ∘ e := by
    funext j
    exact hr j
  have b : LinearIndependent K (A.submatrix r id).row := same.symm ▸ li.comp _ e.injective
  exact ⟨r,b.rank_matrix.trans (Fintype.card_fin _)⟩

/-- Sums may cancel before evaluation. No denominator of an individual
summand has to survive the map to K. -/
theorem specialize (A : Matrix W X R) (f : R →+* K) (g : R →+* F)
    (inj : Function.Injective g) : (A.map f).rank ≤ (A.map g).rank := by
  obtain ⟨r,eq⟩ := row_basis (A.map f)
  rw [submatrix_map] at eq
  obtain ⟨c,nz⟩ := WideMinors.large_iff_rank.mpr eq
  rw [← WideMinors.map_minors] at nz
  have full : WideMinors.Large ((A.submatrix r id).map g) := by
    refine ⟨c,?_⟩
    rw [← WideMinors.map_minors,← map_zero g,inj.ne_iff]
    exact fun e => nz (e ▸ map_zero f)
  have le := rank_submatrix_le (A.map g) r id
  rwa [submatrix_map,WideMinors.large_iff_rank.mp full] at le

theorem scalar_extension (A : Matrix W X K) (f : K →+* F) :
    (A.map f).rank = A.rank := by
  have up := specialize A f (RingHom.id _) Function.injective_id
  have low := specialize A (RingHom.id _) f f.injective
  exact le_antisymm up low

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
