import Mettapedia.GraphTheory.FourColor.StoppedRowC32Classification

/-!
# Compact repair selector for the literal chorded six-port stopping map

Every proper colouring of the twenty-vertex replacement is covered by the
proved input classification. A compact selector supplies three shared vertex
commands. Their outputs and the ring reconstruction are computed, rather
than stored as separate colouring tables. The finite joint checks establish
physical saturated-region switches and retain the exact common edge fields.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowC32Selector

open CubicRotationByteCertificate StoppedRowCommandCheck
open StoppedRowCommandConsumers.ChordedC32 StoppedRowC32Classification
open RotationPatchCommands RotationPatchKempe StoppedRowColourTransport
open GoertzelV24HexagonPairingTargetAwareBoundary

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def maskData : ByteArray := ByteArray.mk #[
  0, 0, 0, 0, 104, 187, 187, 91, 104, 179, 51, 0, 96, 56, 59, 67, 64, 42, 10, 74, 96, 56, 56, 24, 72, 51, 51, 67, 40, 155, 155, 75,
  96, 58, 187, 25, 0, 0, 0, 0, 32, 26, 27, 75, 8, 11, 59, 26, 0, 0, 0, 0, 104, 187, 187, 91, 40, 10, 0, 0, 64, 32, 0, 0,
  96, 144, 128, 67, 40, 139, 139, 75, 32, 136, 136, 73, 104, 153, 128, 0, 72, 42, 136, 73, 0, 0, 0, 0, 8, 137, 8, 8, 0, 129, 131, 67,
  0, 0, 0, 66, 64, 34, 34, 26, 40, 139, 139, 75, 0, 0, 0, 0, 72, 163, 131, 67, 0, 0, 0, 0
]

def seedData : ByteArray := ByteArray.mk #[
  1, 2, 3, 2, 1, 2, 3, 2, 2, 2
]

def ringIndexData : ByteArray := ByteArray.mk #[
  0, 11, 12, 1, 12, 12, 10, 12, 12, 12, 2, 12, 12, 12, 12, 9, 12, 12, 12, 12, 12, 3, 12, 12, 12, 12, 8, 12, 12, 12, 12, 12,
  4, 12, 12, 12, 12, 12, 7, 12, 12, 12, 12, 5, 12, 12, 6, 12
]

def flags (j : Fin 10) (t : Fin 3) (v : Fin 32) : Bool :=
  ((maskData.get! (12 * j.val + 4 * t.val + v.val / 8)).toNat /
    2 ^ (v.val % 8)) % 2 == 1

/-- Choose an actual retained endpoint of each observed original edge. -/
def command (before : Fin 48 → Color) (pair : TaitColorPair)
    (bits : Fin 32 → Bool) (e : Fin 48) : Color :=
  let d := position 32 (source.representatives.read e.val)
  let v := if keep d.1 then d.1 else (source.mate d).1
  if bits v then Color.swap pair.colors.1 pair.colors.2 (before e) else before e

def input (j : Fin 10) : Fin 48 → Color := pullback edgeMap (canonical j)
def after1 (j : Fin 10) : Fin 48 → Color := command (input j) .redBlue (flags j 0)
def after2 (j : Fin 10) : Fin 48 → Color := command (after1 j) .redPurple (flags j 1)
def after3 (j : Fin 10) : Fin 48 → Color := command (after2 j) .redBlue (flags j 2)

def leg (j : Fin 10) (i : Nat) : Color :=
  after3 j (source.edge (position 32 (ports.read (i % 12))))

def partialSum (j : Fin 10) (n : Nat) : Color :=
  (List.range n).foldl (fun c i => c + leg j i) 0

/-- Only internal ring edges are filled; all retained incidences keep after3. -/
def reconstructed (j : Fin 10) (e : Fin 48) : Color :=
  let i := (ringIndexData.get! e.val).toNat
  if i < 12 then colour seedData j.val + partialSum j (i + 1) else after3 j e

/-- Each of the ten cases checks the same three command stages, exact
retention and a computed full proper reconstruction. -/
theorem selector_checked : ∀ j : Fin 10,
    Admitted RS keep (input j) (after1 j) .redBlue (flags j 0) ∧
    Admitted RS keep (after1 j) (after2 j) .redPurple (flags j 1) ∧
    Admitted RS keep (after2 j) (after3 j) .redBlue (flags j 2) ∧
    Retains source keep (after3 j) (reconstructed j) ∧
    StarProper source (fun _ => True) (reconstructed j) := by decide +kernel

end Mettapedia.GraphTheory.FourColor.StoppedRowC32Selector
