import MettapediaFourColor.StraightAngleRead

/-!
# Compute the initial directed relation using the Lean predicates

The first line of each record is a degree word followed by all its
admissible neighbours. A single word on a line has no neighbour.
-/
open FourColor.Augment.Local.Straight.Surround.Pay.Angle

private def word (a : Array ℕ) : Word :=
  (a.size, fun i => a[(i % a.size).toNat]!)

private def display (a : Array ℕ) : String := String.join (a.toList.map toString)

def main : IO Unit := do
  let mut labels := #[]
  for n in [:6] do
    let d := n + 5
    for i in [:3^d] do
      let a := (Array.range d).map (fun j => 5 + i / (3^j) % 3)
      if keeps (n := n) (fun j => a[j.val]!) then labels := labels.push (display a,word a)
  for (w,x) in labels do
    let mut row := #[w]
    for (u,y) in labels do
      if endTest x y && endTest y x then row := row.push u
    IO.println (String.intercalate " " row.toList)
