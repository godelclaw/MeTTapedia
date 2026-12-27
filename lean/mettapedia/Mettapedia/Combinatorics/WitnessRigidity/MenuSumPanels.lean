import Mettapedia.Combinatorics.WitnessRigidity.MenuSumIsolated

/-!
# A single common budget on independently offered components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I X Y P : Type*} [Fintype I] [DecidableEq I] [Preorder P] {A B : I → Type*}
  [∀ i, Fintype (A i)] (R : ∀ i, A i → B i → Prop)
  {F : Finset (Finset I)}

variable (p : ∀ i, A i → B i → P)

def feasible (F : Finset (Finset I)) (x : Panel A F) (z : Panel B F × P) :=
  ∃ i, enabled R F i x z.1 ∧ p i (x.1 i) (z.1.1 i) ≤ z.2

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem feasible_iff (x : Panel A F) (z : Panel B F × P) :
    feasible R p F x z ↔ within R
      (fun i (u : Panel A F) => i ∈ u.2.val) (fun i (v : Panel B F) => i ∈ v.2.val)
      (fun i u => u.1 i) (fun i v => v.1 i) p x z := by
  simp only [feasible,enabled,within,and_assoc]

theorem upper (F : Finset (Finset I)) :
    freeWidth (feasible R p F) univ ≤ ∑ i, width (R i) (p i) univ := by
  have eq := funext (fun x => funext (fun z => propext (feasible_iff R p (F := F) x z)))
  rw [eq]
  apply (cost _ _ _ _ _ _ _).trans
  refine sum_le_sum fun i _ => ?_
  apply width_le_iff.mpr
  intro s _ h
  exact card_le_width (subset_univ _) h

omit [Fintype I] in
noncomputable def alone {C : I → Type*} [∀ i, Nonempty (C i)] (one : ∀ i, {i} ∈ F)
    (i : I) (x : C i) : Panel C F :=
  (Function.update (fun j => Classical.arbitrary (C j)) i x,⟨{i},one i⟩)

theorem identity [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (one : ∀ i, {i} ∈ F) :
    freeWidth (feasible R p F) univ = ∑ i, width (R i) (p i) univ := by
  apply le_antisymm (upper R p F)
  apply lower_cost R p _ (alone one) (alone one)
  · intro i x y b
    simp [feasible,alone,enabled]
  intro i j x y b pass
  obtain ⟨k,⟨⟨h,g⟩,_⟩,_⟩ := pass
  simp [alone] at h g
  exact h.symm.trans g

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
