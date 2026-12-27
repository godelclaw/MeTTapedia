import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingResidual

/-!
# Exact edge-product rank for every regular field specialization
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {K I L V : Type*} [Field K]
variable (P : Layout I L V) (X : V → V → K)
variable [Fintype L] [DecidableEq L]
variable [Fintype I] [DecidableEq I] [Fintype V]

namespace Layout

omit [DecidableEq I] in
theorem label_cost (j : I → Tri) (f : I → Bool) (t : Bool) :
    (∏ v, X v (P.label j f t v)) = P.residual X j t * ∏ i, P.localCost X i j (f i) := by
  rw [← (P.src j).prod_comp (fun v => X v (P.label j f t v))]
  simp only [label_at,Fintype.prod_sum_type,Fintype.prod_prod_type,wiring_inl,wiring_inr]
  exact mul_comm _ _

theorem edges_rank (shape : ∀ i, P.Rect i) (h : Regular X) :
    (P.edges X).rank = 4 ^ Fintype.card I := by
  choose a b ha hb factor using fun i => rectangle P X h.1 i (shape i)
  rw [← rank_unsigned (K := K)]
  apply dense_rank 1 (P.residual X) (fun j => ∏ i, a i (j i)) (fun j => ∏ i, b i (j i))
    (fun _ => prod_ne_zero_iff.mpr (fun _ _ => ha _ _))
    (fun _ => prod_ne_zero_iff.mpr (fun _ _ => hb _ _))
    (P.residual_ne X h) (P.residual_diff X h)
  intro r c
  rw [edges,of_apply]
  unfold board
  rw [label_cost]
  simp only [factor,Finset.prod_mul_distrib,ite_self,Finset.prod_const_one,mul_one]
  rw [← target_eq (selected r c)]
  rfl

end Layout

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
