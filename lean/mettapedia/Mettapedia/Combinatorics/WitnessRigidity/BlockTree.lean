import Mettapedia.Combinatorics.WitnessRigidity.UniformSide

/-!
# The ordered tree of gates with block leaves on both sides

Suppress nodes with a block-free child. The remaining binary
tree keeps the absorber of each gate and the order of its
children. A fee counts extra outside leaf occurrences.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan


inductive BlockTree
  | leaf
  | fork (a : Bool) (left right : BlockTree)


def BlockTree.size : BlockTree → ℕ
  | .leaf => 1
  | .fork _ t u => t.size + u.size

/-- Cost above the number of block leaves to supply all live
outcomes together with the neutral constant of a parent gate. -/
def BlockTree.fee : BlockTree → Bool → ℕ
  | .leaf, _ => 0
  | .fork a t u, b =>
    let k := t.fee a + u.fee a
    if a = b then k else max 1 k

/-- Cost above the number of block leaves to supply all outcomes. -/
def BlockTree.extra : BlockTree → ℕ
  | .leaf => 1
  | .fork a t u => max 1 (t.fee a + u.fee a)

def BlockTree.uniform (b : Bool) : BlockTree → Prop
  | .leaf => True
  | .fork a t u => a = b ∧ t.uniform b ∧ u.uniform b

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}

theorem BlockTree.pos (T : BlockTree) : 0 < T.size := by
  induction T <;> simp only [size] <;> omega

theorem BlockTree.zero : T.fee a = 0 ↔ T.uniform a := by
  induction T with
  | leaf => simp [fee,uniform]
  | fork b t u ih ik =>
    by_cases h : b = a
    · simp [fee,uniform,h,ih,ik]
    simp [fee,uniform,h]

theorem BlockTree.extra_eq (T : BlockTree) (a : Bool) :
    T.extra = max 1 (T.fee a) := by
  cases T with
  | leaf => rfl
  | fork b t u =>
    by_cases h : b = a <;> simp [extra,fee,h]

theorem BlockTree.fee_bound (T : BlockTree) (a : Bool) :
    2 * T.fee a ≤ T.size := by
  induction T generalizing a with
  | leaf => simp [fee,size]
  | fork b t u ih ik =>
    specialize ih b
    specialize ik b
    have := t.pos
    have := u.pos
    simp only [fee,size]
    split <;> omega

theorem BlockTree.bound (p : 2 ≤ T.size) : 2 * T.extra ≤ T.size := by
  rw [extra_eq T false]
  have := T.fee_bound false
  omega

inductive Induces : Diagram → BlockTree → Prop
  | inner (s) : Induces (DeMorgan.inner s) .leaf
  | branch (a : Bool) {D E : Diagram} {T U : BlockTree} : Induces D T → Induces E U →
      Induces (node a D E) (.fork a T U)
  | left (a : Bool) {D E : Diagram} {T : BlockTree} : Induces D T → Formula E → E.c = 0 → Induces (node a D E) T
  | right (a : Bool) {D E : Diagram} {T : BlockTree} : Formula D → D.c = 0 → Induces E T → Induces (node a D E) T

theorem Induces.formula (h : Induces D T) : Formula D := by
  induction h with
  | inner => exact .inner _
  | branch _ _ _ l r => exact .node _ l r
  | left _ _ e _ l => exact .node _ l e
  | right _ d _ _ r => exact .node _ d r

theorem Induces.size (h : Induces D T) : D.c = T.size := by
  induction h with
  | inner => rfl
  | branch _ _ _ l r => simp [node,BlockTree.size,l,r]
  | left _ _ _ z l => simp [node,z,l]
  | right _ _ z _ r => simp [node,z,r]

theorem Induces.live (h : Induces D T) : Nonempty D.Live :=
  h.formula.positive.mpr (h.size.symm ▸ T.pos)

theorem Formula.tree (h : Formula D) (p : 0 < D.c) : ∃ T, Induces D T := by
  induction h with
  | inner => exact ⟨_,.inner _⟩
  | outer => simp [DeMorgan.outer] at p
  | @node a D E d e ih ik =>
    change 0 < D.c + E.c at p
    rcases Nat.eq_zero_or_pos D.c with x|x
    · obtain ⟨T,t⟩ := ik (by omega)
      exact ⟨_,.right _ d x t⟩
    obtain ⟨T,t⟩ := ih x
    rcases Nat.eq_zero_or_pos E.c with y|y
    · exact ⟨_,.left _ t e y⟩
    obtain ⟨U,u⟩ := ik y
    exact ⟨_,.branch _ t u⟩

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
