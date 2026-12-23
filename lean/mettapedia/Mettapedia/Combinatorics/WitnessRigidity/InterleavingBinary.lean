import Mettapedia.Combinatorics.WitnessRigidity.InterleavingWhitman

/-!
# Binary positions and public moves
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
namespace Three
open Tree
variable {X : Type} {f g h : Tree X}
def both (f g : Tree X) := reveal (I := Bool) inferInstance (fun b => if b then f else g)
def either (f g : Tree X) := choose (I := Bool) inferInstance (fun b => if b then f else g)

@[simp] theorem both_win {p : X → Prop} :
    (both f g).guarantees p ↔ f.guarantees p ∧ g.guarantees p := by
  simp [both,guarantees,and_comm]

@[simp] theorem either_win {p : X → Prop} :
    (either f g).guarantees p ↔ f.guarantees p ∨ g.guarantees p := by
  simp [either,guarantees,or_comm]

theorem either_le : either f g ≤ h ↔ f ≤ h ∧ g ≤ h := by
  simp [either,choose_le,and_comm]

theorem le_both : h ≤ both f g ↔ h ≤ f ∧ h ≤ g := by
  simp [both,le_reveal,and_comm]

theorem split {a b : Tree X} : both f g ≤ either a b ↔
    (f ≤ either a b ∨ g ≤ either a b) ∨ (both f g ≤ a ∨ both f g ≤ b) := by
  unfold both either
  rw [whitman]
  simp only [Bool.exists_bool, Bool.false_eq_true,↓reduceIte]
  exact or_congr or_comm or_comm

theorem on_many {I : Type} {a : Nonempty I} {w : I → Tree X} :
    both f g ≤ choose a w ↔
    (f ≤ choose a w ∨ g ≤ choose a w) ∨ ∃ j, both f g ≤ w j := by
  unfold both
  rw [whitman]
  simp only [Bool.exists_bool, Bool.false_eq_true,↓reduceIte]
  exact or_congr or_comm Iff.rfl

end Three

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
