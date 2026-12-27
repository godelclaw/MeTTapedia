import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchSend

/-!
# Binary monotone separators and protocols for a witness coordinate

The maps between labels and coordinates need only respect the witness
relation on legal outputs. Constants are allowed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
open Finset
open scoped Classical

variable {X Y L J : Type*}

noncomputable section

inductive Formula (I : Type*) where
  | bit (i : I)
  | const (b : Bool)
  | join (a b : Formula I)
  | meet (a b : Formula I)

namespace Formula

variable {I : Type*}

def val : Formula I → (I → Prop) → Prop
  | .bit i,z => z i
  | .const b,_ => b
  | .join a b,z => a.val z ∨ b.val z
  | .meet a b,z => a.val z ∧ b.val z

def leaves : Formula I → ℕ
  | .bit _ | .const _ => 1
  | .join a b | .meet a b => leaves a + leaves b

def depth : Formula I → ℕ
  | .bit _ | .const _ => 0
  | .join a b | .meet a b => max a.depth b.depth + 1

/-- An empty side of a transcript imposes no constraints on that side.
Constants keep the cost exact even at unreachable leaves. -/
def fromTree (k : L → I) : Tree X Y L → (X → Prop) → (Y → Prop) → Formula I
  | .leaf l,P,Q =>
    if ∃ x, P x then (if ∃ y, Q y then .bit (k l) else .const true) else .const false
  | .left p a b,P,Q => .join (fromTree k a (fun x => P x ∧ p x) Q)
      (fromTree k b (fun x => P x ∧ ¬p x) Q)
  | .right p a b,P,Q => .meet (fromTree k a P (fun y => Q y ∧ p y))
      (fromTree k b P (fun y => Q y ∧ ¬p y))

def toTree (d : I → L) (fallback : L) (u : X → I → Prop) (v : Y → I → Prop) :
    Formula I → Tree X Y L
  | .bit i => .leaf (d i)
  | .const _ => .leaf fallback
  | .join a b => .left (fun x => a.val (u x))
      (toTree d fallback u v a) (toTree d fallback u v b)
  | .meet a b => .right (fun y => ¬a.val (v y))
      (toTree d fallback u v a) (toTree d fallback u v b)

theorem from_cost (k : L → I) (t : Tree X Y L) (P : X → Prop) (Q : Y → Prop) :
    (fromTree k t P Q).leaves = t.leaves ∧ (fromTree k t P Q).depth = t.depth := by
  induction t generalizing P Q with
  | leaf =>
    unfold fromTree
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  | left _ _ _ a b | right _ _ _ a b =>
    simp [fromTree,leaves,depth,Tree.leaves,Tree.depth,(a _ _).1,(a _ _).2,(b _ _).1,(b _ _).2]

theorem to_cost (d : I → L) (l : L) (u : X → I → Prop) (v : Y → I → Prop) (a : Formula I) :
    (toTree d l u v a).leaves = a.leaves ∧ (toTree d l u v a).depth = a.depth := by
  induction a <;> simp_all [toTree,leaves,depth,Tree.leaves,Tree.depth]

end Formula

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
