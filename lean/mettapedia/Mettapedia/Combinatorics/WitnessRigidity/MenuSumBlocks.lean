import Mettapedia.Combinatorics.WitnessRigidity.MenuSumPanels

/-!
# Exact rank at a common threshold by stacking each interaction before counting
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I P : Type*} [Fintype I] [DecidableEq I] [Preorder P] {A B : I → Type*}
  [∀ i, Fintype (A i)] (R : ∀ i, A i → B i → Prop)
  (p : ∀ i, A i → B i → P) {F : Finset (Finset I)}

/-- Every state selected by a monomial must pass the very same budget. -/
noncomputable def interaction (K : Type*) [Field K] (s : Finset I) :
    Matrix (∀ i, A i) ((∀ i, B i) × P) K :=
  table K fun x z => ∀ i ∈ s, R i (x i) (z.1 i) ∧ p i (x i) (z.1 i) ≤ z.2

abbrev Columns (B : I → Type*) (P : Type*) (F : Finset (Finset I)) :=
  ((∀ i, B i) × P) × ↥F

def reorder : Columns B P F ≃ Panel B F × P where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem indicator_product (K : Type*) [Field K] (s : Finset I) (x : ∀ i, A i)
    (z : (∀ i, B i) × P) :
    (∏ i ∈ s, table K (test (R i) (p i)) (x i) (z.1 i,z.2)) =
      interaction R p K s x z := by
  by_cases e : ∀ i ∈ s, R i (x i) (z.1 i) ∧ p i (x i) (z.1 i) ≤ z.2
  · rw [prod_eq_one (fun i hi => by simp [test,table,e i hi])]
    exact (ite_eq_left e).symm
  obtain ⟨i,hi,no⟩ : ∃ i ∈ s, ¬ (R i (x i) (z.1 i) ∧ p i (x i) (z.1 i) ≤ z.2) := by
    by_contra! h
    exact e h
  rw [prod_eq_zero hi (ite_eq_right no)]
  exact (ite_eq_right e).symm

def common (F : Finset (Finset I)) (i : I) (x : Panel A F) (z : Columns B P F) :=
  (i ∈ x.2.val ∧ i ∈ z.2.val) ∧ test (R i) (p i) (x.1 i) (z.1.1 i,z.1.2)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem available (down : Downward F) : JointRank.Covers F (common R p F) := by
  intro x z s h
  exact down _ x.2.property _ (fun i hi => (h i hi).1.1)

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem permute (K : Type*) [Field K] (F : Finset (Finset I)) :
    (table K (feasible R p F)).submatrix id reorder = table K (accepts (common R p F)) := by
  ext x z
  simp [table,feasible,enabled,accepts,common,reorder,test,and_assoc]

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
