import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Range
import Mathlib.Tactic

/-!
# Joint colour-word generation on a ten-cycle layer

Every relation entry records the two five-port observations of one full
cycle field. The fields are generated recursively; no witness table is
stored. Ten types encode the unordered singleton positions in a valid
five-port word, with the five adjacent pairs forming the cap base.
-/
namespace FourColor.FivePortLayerCode


def chains : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, previous => [1,2,3].flatMap fun c =>
      if c == previous then [] else (chains n c).map (c :: ·)

def fields : List (List Nat) :=
  ((chains 9 1).filter fun tail => tail.getLast! != 1).map (1 :: ·)

def boundary (edges : List Nat) : List Nat :=
  (List.range 10).map fun i => Nat.xor (edges[i]!) (edges[(i+9)%10]!)

def kind (word : List Nat) : Option Nat :=
  let counts := [1,2,3].map fun c => word.count c
  if counts != [3,1,1] && counts != [1,3,1] && counts != [1,1,3] then none
  else
    let selected := (List.range 5).filter fun i => word.count word[i]! == 1
    let singles := selected.foldl (fun mask i => mask + 2^i) 0
    some ([3,5,9,17,6,10,18,12,20,24].idxOf singles)

def ports (mask : Nat) (inside : Bool) (word : List Nat) : List Nat :=
  ((List.range 10).filter fun i => mask.testBit i == inside).map (word[·]!)

def relation (mask : Nat) : List (Nat × Nat) :=
  (fields.filterMap fun edges =>
    let word := boundary edges
    match kind (ports mask true word), kind (ports mask false word) with
    | some a, some b => some (a,b)
    | _, _ => none).eraseDups

def rows (mask : Nat) : List Nat :=
  let rel := relation mask
  (List.range 10).map fun b => rel.foldl (fun result (a,c) =>
    if b == c then Nat.lor result (2^a) else result) 0

def count (mask : Nat) : Nat :=
  ((List.range 10).filter mask.testBit).length

def base : Nat := 665

def good (mask : Nat) : Bool := 6 ≤ count mask || Nat.land mask base == base

def image (relationRows : List Nat) (support : Nat) : Nat :=
  ((List.range 10).filter support.testBit).foldl
    (fun result b => Nat.lor result relationRows[b]!) 0

def supports : List Nat := (List.range 1024).filter fun s => count s == 6

def check (mask : Nat) : Bool :=
  let r := rows mask
  (base :: supports).all fun s => good (image r s)


end FourColor.FivePortLayerCode
