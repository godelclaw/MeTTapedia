import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestRank

/-!
# Factor the matrix on a single mask, including zero and singular masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}
open Sum
variable (e : Frame V t d)

noncomputable def axis (K : Type*) [Field K] (I : Slice V t) (i : Fin t) (v : V) : K :=
  if v = pick I i then 1 else 0

def tail (u : V → V → K) (i : Fin d) : V → K := u (e (inr i))

noncomputable def factor (u : V → V → K) (l : Fin t → Pair t) (I : Slice V t) :=
  ∏ i, u (e (inl (l i))) (pick I i)

omit [Fintype V] in
theorem axes (p : Perm V) (I J : Slice V t) :
    (∏ i, axis K I i (p (e (inl (inl i))))) *
      (∏ i, axis K J i (p (e (inl (inr i))))) =
      if Agrees e p I J then 1 else 0 := by
  have eq : Agrees e p I J ↔
      (∀ i, p (e (inl (inl i))) = pick I i) ∧ (∀ i, p (e (inl (inr i))) = pick J i) := by
    refine ⟨fun h => ⟨fun i => h (inl i),fun i => h (inr i)⟩,fun h i => ?_⟩
    cases i
    · exact h.1 _
    · exact h.2 _
  simp only [axis,Finset.prod_boole,mem_univ,true_implies,eq]
  split_ifs <;> simp_all

theorem single_mask (u : V → V → K) :
    linear (weight e K) (product u) = diagonal (factor e u inl) *
      pairing e (axis K) (tail e u) (axis K) * diagonal (factor e u inr) := by
  ext I J
  rw [mul_diagonal,diagonal_mul]
  simp only [linear,of_apply,pairing,values,volume,axes,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : Agrees e p I J
  · have l (i : Fin t) : p (e (inl (inl i))) = pick I i := h (inl i)
    have r (i : Fin t) : p (e (inl (inr i))) = pick J i := h (inr i)
    unfold product
    rw [blocks e]
    simp only [l,r,weight,h,↓reduceIte,factor,tail]
    ring
  simp [weight,h]

theorem budget (u : V → V → K) : (linear (weight e K) (product u)).rank ≤ (2*t).choose t := by
  rw [single_mask]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_pairing _ _ _ _))

/-- The same budget holds with additional edge weights. This allows different
choices of the final rows even when the all-ones count vanishes. -/
theorem weighted (b u : V → V → K) :
    (linear (fun I J p => weight e K I J p * product b p) (product u)).rank ≤
      (2*t).choose t := by
  convert budget e (fun i j => b i j * u i j) using 2
  ext I J
  simp [linear,product,Finset.prod_mul_distrib,mul_assoc]

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
