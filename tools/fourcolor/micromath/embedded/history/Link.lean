import MettapediaFourColor.MicroAccept

/-! Run the instruction-level linker on the five junction modules. -/

open Mettapedia.Languages.Micromath InstructionSemantics PersistentReplay
open FourColor.MicroLink

private def fields (line : String) : IO (List Nat) := do
  match (line.splitOn " ").mapM String.toNat? with
  | some xs => return xs
  | none => throw <| IO.userError "bad operand"

private def decode (row : List Nat) : IO Instruction := do
  match row with
  | [1] => return .opaque
  | [2,f,x,y,d] => return .define f x y d
  | [3,x,y,d] => return .infer (.proj1 x y) d
  | [4,x,y,d] => return .infer (.proj2 x y) d
  | [5,x,d] => return .infer (.refl x) d
  | [6,i,j,k,l,d] => return .infer (.subst1 i j k l) d
  | [7,i,j,k,l,d] => return .infer (.subst2 i j k l) d
  | _ => throw <| IO.userError "bad instruction"

private def encode : Instruction → List Nat
  | .opaque => [1]
  | .define f x y d => [2,f,x,y,d]
  | .infer (.proj1 x y) d => [3,x,y,d]
  | .infer (.proj2 x y) d => [4,x,y,d]
  | .infer (.refl x) d => [5,x,d]
  | .infer (.subst1 i j k l) d => [6,i,j,k,l,d]
  | .infer (.subst2 i j k l) d => [7,i,j,k,l,d]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected directory"
  let root : System.FilePath := dir
  let mut snap : Array Claim := #[]
  for line in ← IO.FS.lines (root / "start") do
    let [a,b,c,d] ← fields line | throw <| IO.userError "bad snapshot"
    snap := snap.push ⟨a,b,c,d⟩
  let start : State := ⟨186,fun i => snap[i]?.getD (projectionFirst 0 0)⟩
  let mut pieces := #[]
  for name in ["carry","request","reverse","concatenate","flow"] do
    let mut ops := #[]
    for line in ← IO.FS.lines (root / name) do
      ops := ops.push (← decode (← fields line))
    pieces := pieces.push ops.toList
  let parts := pieces.toList
  unless parts.map List.length = [9121,20190,12693,13680,7205] do
    throw <| IO.userError "unexpected module lengths"
  unless accepts start parts [70,115,141,168,182] do
    throw <| IO.userError "producer or export rejected"
  if accepts start parts [115,70,141,168,182] then
    throw <| IO.userError "swapped exports accepted"
  let some linked := compiled junctionLayout parts joinFive
    | throw <| IO.userError "link failed"
  let out ← IO.FS.Handle.mk (root / "linked") .write
  for op in linked do
    out.putStrLn (String.intercalate " " ((encode op).map toString))
