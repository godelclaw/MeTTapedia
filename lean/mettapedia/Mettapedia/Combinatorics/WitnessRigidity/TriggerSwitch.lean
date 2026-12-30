import Mettapedia.Combinatorics.WitnessRigidity.TriggerDeficit

/-!
# Balancing positive and negative covers under an exterior condition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {P Q : Finset I → Prop}

def flip (F : Finset I) (x : Pair I) : Pair I :=
  fun i => if i ∈ F then (x i).map Bool.not else x i

omit [Fintype I] in
theorem flip_involutive (F : Finset I) : Function.Involutive (flip F) := by
  intro x
  funext i
  by_cases h : i ∈ F
  · cases he : x i with
    | none => simp [flip,h,he]
    | some b => cases b <;> simp [flip,h,he]
  simp [flip,h]

theorem flip_cover (F : Finset I) (x : Pair I) :
    F ⊆ active (flip F x) ↔ F ⊆ passive x := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  cases h : x i with
  | none => simp [flip,mem_active,mem_passive,hi,h]
  | some b => cases b <;> simp [flip,mem_active,mem_passive,hi,h]

theorem flip_inside (ht : F ⊆ T) (x : Pair I) :
    active (flip F x) ⊆ T ↔ active x ⊆ T := by
  apply forall_congr'
  intro i
  by_cases h : i ∈ F
  · exact iff_of_true (fun _ => ht h) (fun _ => ht h)
  simp [mem_active,flip,h]

theorem balanced (ht : F ⊆ T) :
    (∑ x : Pair I, mark (active x ⊆ T ∧ F ⊆ active x)) =
    ∑ x : Pair I, mark (active x ⊆ T ∧ F ⊆ passive x) := by
  let e := (flip_involutive F).toPerm
  apply Fintype.sum_equiv e.symm
  intro x
  have he : flip F (e.symm x) = x := e.apply_symm_apply x
  rw [← flip_inside ht (e.symm x),← flip_cover F (e.symm x),he]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
