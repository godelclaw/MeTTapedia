import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankSpecialize

/-!
# A sum of low rank tables has rank at most the sum of their ranks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K F R W X : Type*} [Field K] [Field F] [CommRing R]
  [Fintype W] [Fintype X]

theorem addition (A B : Matrix W X K) : (A+B).rank ≤ A.rank + B.rank := by
  let U := Submodule.span K (Set.range A.col)
  let V := Submodule.span K (Set.range B.col)
  have incl : Submodule.span K (Set.range (A+B).col) ≤ U ⊔ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨A.col i,Submodule.subset_span ⟨i,rfl⟩,
      B.col i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  simp only [rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono incl).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq U V))

omit [Fintype W] in
theorem scalar (A : Matrix W X K) (c : K) : (c • A).rank ≤ A.rank := by
  by_cases e : c = 0
  · simp [e]
  exact (rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero e)).le

theorem finite_sum {T : Type*} (A : T → Matrix W X K) (c : T → K) (s : Finset T)
    {r : ℕ} (h : ∀ i, (A i).rank ≤ r) :
    (∑ i ∈ s, c i • A i).rank ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ne ih =>
    rw [sum_insert ne,card_insert_of_notMem ne,Nat.succ_mul,add_comm (s.card * r)]
    exact (addition _ _).trans (Nat.add_le_add ((scalar _ _).trans (h i)) ih)

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
