import MettapediaFourColor.AngleCircleBook
import Lean

/-!
# Find missing faces and record when each edge can be discarded
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/- This is a proof producer. Its only output is a finite tree.
The correctness theorem quantifies over arbitrary such trees. -/
namespace Search

abbrev Ledger := Std.HashMap ℕ Record

def sort (d : Ledger) := d.toList.mergeSort (fun x y => x.1 ≤ y.1)

def tree : ℕ → List (ℕ × Record) → Book
  | 0, _ => .empty
  | n+1, rows =>
    let k := rows.length / 2
    match rows.drop k with
    | [] => .empty
    | (a,r)::t => .node a r (tree n (rows.take k)) (tree n t)

def fromRows (d : Ledger) : Book := tree 32 (sort d)

def initialLedger (Γ : Graph) : Ledger :=
  Γ.foldl (fun u r => u.insert r.1 (r.2.eraseDups.map (fun y => (y,0)))) {}

def advance (g : Moves) (B : Book) (r : ℕ) (d : Ledger) : Ledger :=
  d.toList.foldl (fun u f => u.insert f.1 (f.2.map (fun p =>
    if p.2 == 0 && (!face g B f.1 p.1 r || !face g B p.1 f.1 r)
      then (p.1,r) else p))) {}

def forecast (g : Moves) (Γ : Graph) (n : ℕ) : Book :=
  fromRows <| (List.range n).foldl
    (fun d i => advance g (fromRows d) (i+1) d) (initialLedger Γ)

open Lean in
def expr : Book → Expr
  | .empty => mkConst ``Book.empty
  | .node k l a b => mkApp4 (mkConst ``Book.node) (toExpr k) (toExpr l) (expr a) (expr b)

end Search

def rootMoves : Moves := ⟨next, prev⟩

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
