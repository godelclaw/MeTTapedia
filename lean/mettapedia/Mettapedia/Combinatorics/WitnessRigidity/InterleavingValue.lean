import Mettapedia.Combinatorics.WitnessRigidity.InterleavingContext
import Mathlib.Order.Concept

/-!
# Complete lattice tests for a joint guarantee
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {g : Tree X} {h : Tree Y} {k : Tree Z}
variable {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → Z → Prop}
variable {L : Type*} [CompleteLattice L] {A : X → L} {B : Y → L}
namespace Tree

def value (A : X → L) : Tree X → L
  | .done x => A x
  | .choose _ f => ⨆ i, value A (f i)
  | .reveal _ f => ⨅ i, value A (f i)

def cost (A : X → L) (g : Tree X) := value A g.dual

@[simp] theorem cost_done (x : X) : cost A (.done x) = A x := rfl
@[simp] theorem cost_choose {I : Type u} (a : Nonempty I) (f : I → Tree X) :
    cost A (.choose a f) = ⨅ i, cost A (f i) := rfl
@[simp] theorem cost_reveal {I : Type u} (a : Nonempty I) (f : I → Tree X) :
    cost A (.reveal a f) = ⨆ i, cost A (f i) := rfl

end Tree

theorem Joint.price (t : Joint R g h) (e : ∀ x y, R x y → A x ≤ B y) :
    g.cost A ≤ h.value B := by
  induction t with
  | endAt h => exact e _ _ h
  | left i _ ih => rw [Tree.cost_choose]; exact iInf_le_of_le i ih
  | right i _ ih => rw [Tree.value]; exact le_iSup_of_le i ih
  | seeLeft _ ih => rw [Tree.cost_reveal]; exact iSup_le ih
  | seeRight _ ih => rw [Tree.value]; exact le_iInf ih

theorem Compares.price (t : Compares R g h) (e : ∀ x y, R x y → A x ≤ B y) :
    g.value A ≤ h.value B := by
  simpa [Tree.cost] using Joint.price t e

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
