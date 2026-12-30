import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionOptimal

/-!
# Equal pair counts and different profiles in two optimal thirty-five column arrays
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {V : Panel} {i j x y : Point} {b : Bool} {T : Test}


theorem filter_decision {α : Type} (V : Finset α) (p : α → Prop) (a b : DecidablePred p) :
    @Finset.filter α p a V = @Finset.filter α p b V := by
  rw [Subsingleton.elim a b]

theorem joint_eq (V : Panel) (i j : Point) :
    joint V i j = (together V i j).card := by
  apply congrArg Finset.card
  apply filter_decision

theorem joined_eq (V : Panel) (i j x : Point) :
    joined V i j x = (reach V i j x).card := by
  apply congrArg Finset.card
  apply filter_decision

theorem adjacent (b : Bool) (i : Point) :
    Double (cyclic b) i (i+1) (i+ -1) 12 b := by
  have he : 0 ≠ (1:Point) := by decide
  have hf : 0 ≠ (-1:Point) := by decide
  refine ⟨?_,?_,fun h => (by decide : (1:Point) ≠ -1) (add_left_cancel h),?_,?_,?_⟩
  · exact fun h => he (add_left_cancel (show i+0 = i+1 by rw [add_zero]; exact h))
  · exact fun h => hf (add_left_cancel (show i+0 = i+ -1 by rw [add_zero]; exact h))
  · rw [joint_eq,shifted_count,sub_self]
    decide
  · intro j hij
    rw [joint_eq,shifted_count,pattern,ite_eq_right (mt sub_eq_zero.mp hij.symm)]
    simp only [sub_eq_iff_eq_add',add_comm i]
  rw [joined_eq,shifted_reach]

theorem standard (b : Bool) :
    Regular (cyclic b) 12 (fun i => i+1) (fun i => i+ -1) (fun _ => b) :=
  ⟨uniform b,by simp,by decide,adjacent b⟩

theorem separation :
    (∀ b, (cyclic b).card = 105 ∧ ArrayCovers (cyclic b) 2 ∧
        ∀ T ∈ cyclic b, T.card = 4) ∧
    (∀ V : Panel, CoverTwo V → (∀ T ∈ V, T.card ≤ 4) → 105 ≤ V.card) ∧
    (∀ i j, joint (cyclic false) i j = joint (cyclic true) i j) ∧
    ∀ i, visible (cyclic false) i 2 = 9 ∧ visible (cyclic true) i 2 = 8 := by
  refine ⟨fun b => ⟨size b,(standard b).array,uniform b⟩,fun V hv hw => ?_,?_,?_⟩
  · rw [← size false]
    exact (standard false).minimum hv hw
  · intro i j
    rw [joint_eq,joint_eq,shifted_count,shifted_count]
  intro i
  rw [(standard false).profile,(standard true).profile]
  decide

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
