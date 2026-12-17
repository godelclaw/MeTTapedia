import Mettapedia.Combinatorics.WitnessRigidity.BlockDemand

/-!
# Three-corner completion on outside assignments

Two diagonals have the same unordered pair of bits at every
position precisely when their medians against every third input
agree. Completion of rectangles is weaker than closure under an
unrestricted affine operation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {q : Bool → Prop} {R : D.Out → Prop} {S : E.Out → Prop}
variable {P : (node a D E).Out → Prop} {x : D.Out} {y : E.Out}

def EqualPairs (D : Diagram) (x y z w : D.Out) :=
  ∀ t, D.median x y t = D.median z w t

def Complete (D : Diagram) (R : D.Out → Prop) :=
  ∀ x y z w, EqualPairs D x y z w → R x → R y → R z → R w

theorem Formula.symmetric (t : Formula D) (x y z : D.Out) :
    D.median x y z = D.median y x z := by
  induction t with
  | inner => rfl
  | outer s =>
    change Bool at x y z
    cases x <;> cases y <;> rfl
  | node _ _ _ l r => exact Prod.ext (l _ _ _) (r _ _ _)

theorem Complete.left (h : Complete (node a D E) P) (y : E.Out) :
    Complete D (fun x => P (x,y)) := by
  intro u v w z e
  exact h _ _ _ _ (fun t => Prod.ext (e t.1) rfl)

theorem Complete.right (h : Complete (node a D E) P) (x : D.Out) :
    Complete E (fun y => P (x,y)) := by
  intro u v w z e
  exact h _ _ _ _ (fun t => Prod.ext rfl (e t.2))

theorem Complete.cross (h : Complete (node a D E) P) (d : Formula D)
    {u : D.Out} {v : E.Out} (l : P (u,y)) (r : P (x,v)) (m : P (x,y)) : P (u,v) :=
  h (u,y) (x,v) (x,y) (u,v) (fun t => Prod.ext (d.symmetric _ _ t.1) rfl) l r m

theorem Complete.all (h : Complete (node a D E) P) (d : Formula D)
    (l : ∀ u, P (u,y)) (r : ∀ v, P (x,v)) :
    ∀ w, P w := fun w => h.cross d (l w.1) (r w.2) (l x)

def UniqueAt (D : Diagram) (x : D.Out) (r : Code D.Live) :=
  D.cut x = r ∧ ∀ z, D.cut z = r → z = x

theorem UniqueAt.both {i : D.Live} {j : E.Live}
    (l : UniqueAt D x (.inr i)) (r : UniqueAt E y (.inr j)) (a : Bool) :
    UniqueAt (node a D E) (x,y) (.inr (.inr (.inr (i,j)))) := by
  refine ⟨(pair_iff (x := D.cut x) (y := E.cut y) i j).mpr ⟨l.1,r.1⟩,fun z hz => ?_⟩
  have p := (pair_iff (x := D.cut z.1) (y := E.cut z.2) i j).mp hz
  exact Prod.ext (l.2 _ p.1) (r.2 _ p.2)

def Seen (D : Diagram) (R : D.Out → Prop) (r : Code D.Live) :=
  ∃ x, R x ∧ D.cut x = r

structure Displays (D : Diagram) (q : Bool → Prop) (R : D.Out → Prop) : Prop where
  live : ∀ i, Seen D R (.inr i)
  forced : ∀ b, q b → Seen D R (.inl b)

structure Rigid (D : Diagram) (q : Bool → Prop) : Prop where
  anchor : ∃ (x : D.Out) (i : D.Live), UniqueAt D x (.inr i)
  spans : ∀ {R}, Complete D R → Displays D q R → ∀ x, R x

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
