import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorLimits

/-!
# Full rank from maximal surviving blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t : ℕ}

variable {I : Type*} [Fintype I] [DecidableEq I] {U : I → Type*}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

/-- A degree may contain many incomparable blocks. Only larger degrees
may contribute to a row block besides its own diagonal block. -/
theorem leading (M : Matrix (Sigma U) (Sigma U) K) (degree : I → ℕ)
    (diag : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    (off : ∀ i j, i ≠ j → degree j ≤ degree i → ∀ u v, M ⟨i,u⟩ ⟨j,v⟩ = 0) :
    IsUnit M := by
  suffices ker : ∀ x, M *ᵥ x = 0 → x = 0 by
    refine mulVec_injective_iff_isUnit.mp fun x y e => sub_eq_zero.mp (ker _ ?_)
    rw [mulVec_sub,e,sub_self]
  intro x hx
  by_contra bad
  let s := univ.filter (fun z : Sigma U => x z ≠ 0)
  have ex : s.Nonempty := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp bad
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨⟨i,u⟩,nonzero,top⟩ := exists_max_image s (fun z => degree z.1) ex
  have none : (M.submatrix (Sigma.mk i) (Sigma.mk i)) *ᵥ (fun v => x ⟨i,v⟩) = 0 := by
    funext w
    have e := congrFun hx ⟨i,w⟩
    rw [mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single_of_mem i (mem_univ _)] at e
    · exact e
    intro j _ ne
    refine sum_eq_zero fun v _ => ?_
    by_cases h : x ⟨j,v⟩ = 0
    · rw [h,mul_zero]
    have le : degree j ≤ degree i := top ⟨j,v⟩ (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [off i j ne.symm le,zero_mul]
  have zero := mulVec_injective_iff_isUnit.mpr (diag i) (none.trans (mulVec_zero _).symm)
  exact (mem_filter.mp nonzero).2 (congrFun zero u)

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
