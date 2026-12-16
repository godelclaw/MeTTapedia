import Mettapedia.ProbabilityTheory.WitnessWeightsCheck
import Mettapedia.ProbabilityTheory.WitnessWeightsCounts

open Mettapedia.ProbabilityTheory.WitnessWeights

def row (x : World 3) : Nat := (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat

def profileOf (n : Nat) : Profile 3 :=
  let t := fun x => (n / 5^(row x)) % 5
  ⟨fun x => decide (3 ≤ t x), fun x => if t x = 0 then 0 else 1 + (t x - 1)%2⟩

def main (args : List String) : IO Unit := do
  let limit := (args.head?.bind String.toNat?).getD 390624
  let start := (args[2]?.bind String.toNat?).getD 0
  let mut safe := 0
  let mut total := 0
  let mut hidden := 0
  let mut data := ByteArray.empty
  for i in [start+1:limit+1] do
    let P := profileOf i
    let ok := decide (∃ s, Split P s)
    let grid := decide (∀ k, MatchAt P k)
    if ok != grid then throw (IO.userError s!"split and grid disagree at {i}")
    if ok then safe := safe + 1
    let fair := decide (MatchAt P (fun _ => 0))
    if fair && !ok then hidden := hidden + 1
    if ∀ x, P.m x ≠ 0 then
      total := total+1
      if ok != (sameCount P == crossCount P) then throw (IO.userError s!"count error at {i}")
    data := data.push (if ok then 2 else if fair then 1 else 0)
  IO.println s!"{limit-start} profiles, {safe} safe, {hidden} hidden by fair prior, {total} total"
  if let some file := args[1]? then IO.FS.writeBinFile (System.FilePath.mk file) data
