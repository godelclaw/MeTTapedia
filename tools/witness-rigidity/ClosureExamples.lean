import Mettapedia.Combinatorics.WitnessRigidity.ClosureAlgorithm

/-!
Run the verified decision procedure on the same weights used by the
full-matrix check. Each line contains p, n, the layer mask, degree
bound and the output mask in decimal.
-/

open Mettapedia.Combinatorics.WitnessRigidity.LayerClosure

private def exercise (p : ℕ) [Fact p.Prime] (n mask d : ℕ) : IO Unit := do
  let E := (Finset.range (n+1)).filter fun i => mask.testBit i
  let result := closureWeights p n d E
  let out := result.sum fun i => 2^i
  IO.println s!"{p} {n} {mask} {d} {out}"

private def sweep (p : ℕ) [Fact p.Prime] : IO Unit := do
  for n in [:6] do
    for mask in [:2^(n+1)] do
      for d in [:n+1] do
        exercise p n mask d
  for n in [6:9] do
    for mask in [1, 2, 8, 9, 41, 66, 85, 111] do
      for d in [:n+1] do
        exercise p n mask d

def main : IO Unit := do
  sweep 2
  sweep 3
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  sweep 5
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  sweep 7
