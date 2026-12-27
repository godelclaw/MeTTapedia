import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointStar

/-!
# The difference in leaf counts controls full spark
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
open Finset Matrix PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {m n : ℕ}

theorem equations (t : Fin m → Bool) (v : Vertex m → K) (h : star K t *ᵥ v = 0) :
    v (right m) = -v (left m) ∧
    (∀ i, v (leaf i) = sign K (t i) * v (left m)) ∧
    v 0 = -((∑ i, sign K (t i)) * v (left m)) := by
  have hr : v (right m) = -v (left m) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← dot_edge]
    exact congrFun h (0 : Fin (m+1)).succ
  have hl (i : Fin m) : v (leaf i) = sign K (t i) * v (left m) := by
    have e : v (leaf i) + v (side (t i) m) = 0 := by
      rw [← dot_edge]
      exact congrFun h i.succ.succ
    cases b : t i <;> simpa [side,sign,b,hr] using eq_neg_of_add_eq_zero_left e
  refine ⟨hr,hl,?_⟩
  have eq : ∑ j, v j = 0 := by
    have : (1 : Vertex m → K) ⬝ᵥ v = 0 := congrFun h 0
    simpa [dotProduct] using this
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at eq
  change v 0 + (v (left m) + (v (right m) + ∑ i, v (leaf i))) = 0 at eq
  simp only [hr,hl,← add_assoc,add_neg_cancel_right,← sum_mul] at eq
  exact eq_neg_of_add_eq_zero_left eq

theorem sufficient (t : Fin m → Bool) (ne : (∑ i, sign K (t i)) ≠ 0) :
    Cube K (m+2) (m+3) := by
  refine ⟨star K t,⟨0,rfl⟩,star_binary K t,spark ?_⟩
  intro v h j hj
  obtain ⟨hr,hl,hd⟩ := equations t v h
  have zero : v (left m) = 0 := by
    cases j using Fin.cases with
    | zero => exact (mul_eq_zero.mp (neg_eq_zero.mp (hd.symm.trans hj))).resolve_left ne
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hj
      | succ i =>
        cases i using Fin.cases with
        | zero => exact neg_eq_zero.mp (hr.symm.trans hj)
        | succ i =>
          exact (mul_eq_zero.mp ((hl i).symm.trans hj)).resolve_left
            (by cases b : t i <;> simp [sign])
  funext k
  cases k using Fin.cases with
  | zero => simpa [zero] using hd
  | succ i =>
    cases i using Fin.cases with
    | zero => exact zero
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hr.trans (by simp [zero])
      | succ i => exact (hl i).trans (by simp [zero])

end Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
