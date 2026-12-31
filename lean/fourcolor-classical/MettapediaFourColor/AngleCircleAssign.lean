import MettapediaFourColor.AngleCircleRules

/-!
# Finding an assignment of edge bits
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

namespace Search

/-- The order on unordered pairs is lexicographic in the packed
endpoint labels, with the smaller endpoint first. This proposed
choice of bits has no force until every ring has been checked. -/
def choices : ℕ :=
  0x1e464c889ba6b0a86bce00091471b8362200020e1ba32d004800781104030040c51888c499fc85e661a11c3

def surviving : Book → List ℕ
  | .empty => []
  | .node k l a b =>
    let middle := if l.any (fun p => p.2 == 0) then [k] else []
    surviving a ++ middle ++ surviving b

def possible (x : ℕ) :=
  let w := decode (top x)
  (if thinAt w (w.1-5) then 1 else 0) + (if tiledAt w (w.1-5) then 2 else 0)

def modes (rows : Graph) : Std.HashMap ℕ ℕ :=
  let init := rows.foldl (fun u r => u.insert r.1 (possible r.1)) ({} : Std.HashMap ℕ ℕ)
  (List.range 32).foldl (fun d _ =>
    rows.foldl (fun u r =>
      let k := (ahead r.1 :: behind r.1 :: r.2).foldl
        (fun v i => v &&& d.getD i 0) (d.getD r.1 0)
      u.insert r.1 k) d) init

def plan (B : Book) : Book := Id.run do
  let rows := (surviving B).map fun x => (x,(kept B x).mergeSort)
  let flags := modes rows
  let mut d : Ledger := {}
  let mut i := 0
  for (x,ys) in rows do
    let mut bits : Record := []
    for y in ys do
      if x ≤ y then
        if choices.testBit i then bits := (y,1) :: bits
        i := i + 1
    let kind := flags.getD x 0
    d := d.insert x ((0,if kind == 3 then 1 else kind) :: bits)
  return fromRows d

end Search

def ruleOf (B : Book) : Rule where
  kind x := ((B.get x).headD (0,0)).2
  edge x y := (B.get x).any fun e => e.1 == y && e.2 == 1

open Lean Elab Term in
elab "sharedAngles%" : term => return Search.expr (Search.plan Search.layers.2)

set_option maxHeartbeats 30000000 in
-- Untrusted search for compatible repairs at the surviving labels.
noncomputable def proposed : Rule := ruleOf sharedAngles%

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
