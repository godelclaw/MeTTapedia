import Mettapedia.Combinatorics.WitnessRigidity.JointRankStates

/-!
# Attainment by partial offers and requests for any hereditary family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I K : Type*} [Field K] {A B : I → Type*}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  {F : Finset (Finset I)}

variable (R : ∀ i, A i → B i → Prop)

def enabled (F : Finset (Finset I)) (i : I) (x : Panel A F) (y : Panel B F) :=
  (i ∈ x.2.val ∧ i ∈ y.2.val) ∧ R i (x.1 i) (y.1 i)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem legal (down : Downward F) : Covers F (enabled R F) := by
  intro x y s h
  exact down _ x.2.property _ (fun i hi => (h i hi).1.1)

omit [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem joint (K : Type*) [Field K] (down : Downward F) :
    table K (accepts (enabled R F)) = lift F (sign K) (fun i => table K (R i)) := by
  rw [indicator K (legal R down)]
  ext x y
  simp only [combine,lift,of_apply]
  apply congrArg (observe F (sign K))
  funext i
  by_cases e : i ∈ x.2.val ∧ i ∈ y.2.val
  · by_cases r : R i (x.1 i) (y.1 i) <;> simp [table,enabled,localValue,e,r]
  simp [table,enabled,localValue,e]

theorem sharp (K : Type*) [Field K] [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (down : Downward F) :
    (table K (accepts (enabled R F))).rank = weight F (fun i => (table K (R i)).rank) := by
  rw [joint R K down,exact_rank,sign_volume]

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem silence (a : ∀ i, A i) (b : ∀ i, B i)
    (left : ∀ i y, ¬ R i (a i) y) (right : ∀ i x, ¬ R i x (b i)) (i : I)
    (x : Panel A F) (y : Panel B F) :
    enabled R F i x y ↔
      R i (if i ∈ x.2.val then x.1 i else a i) (if i ∈ y.2.val then y.1 i else b i) := by
  unfold enabled
  split_ifs <;> simp_all

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
