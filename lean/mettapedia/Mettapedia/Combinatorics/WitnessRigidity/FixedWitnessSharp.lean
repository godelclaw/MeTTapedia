import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessPerturb

/-!
# A three-row nonnegative price table attains the stability constant
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

noncomputable def flat : Option Bool → Bool → ℝ
  | some false, false => 5
  | _, _ => 1

noncomputable def moved : Option Bool → Bool → ℝ
  | none, false => 2
  | some true, true => 2
  | some false, false => 6
  | _, _ => 0

theorem rivals_ne : rivals.Nonempty := ⟨some true,by simp [rivals]⟩

theorem sharp :
    (∀ v x, 0 ≤ flat v x ∧ 0 ≤ moved v x ∧ |moved v x - flat v x| = 1) ∧
    penalty flat none rivals_ne = 0 ∧ penalty moved none rivals_ne = 4 := by
  have bound (v x) : 0 ≤ flat v x ∧ 0 ≤ moved v x ∧ |moved v x - flat v x| = 1 := by
    rcases v with _ | (_ | _) <;> cases x <;> norm_num [moved,flat]
  have zero : penalty flat none rivals_ne = 0 := by
    apply le_antisymm _ (nonneg ..)
    apply (joint_iff _).mp
    refine ⟨false,trivial,fun v hv _ z _ => ⟨trivial,?_⟩⟩
    simp [rivals] at hv
    rcases hv with rfl | rfl <;> cases z <;> norm_num [gap,flat]
  refine ⟨bound,zero,le_antisymm ?_ ?_⟩
  · have le := stable (w := none) rivals_ne (fun v x => (bound v x).2.2.le)
    linarith [(abs_le.mp le).2]
  apply (le_penalty _).mpr
  intro x
  cases x
  · refine ⟨some true,by simp [rivals],?_⟩
    unfold loss
    have ge := gap_le moved none (some true) true
    norm_num [gap,moved] at ge ⊢
    linarith
  refine ⟨some false,by simp [rivals],?_⟩
  unfold loss
  have ge := gap_le moved none (some false) false
  norm_num [gap,moved] at ge ⊢
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
