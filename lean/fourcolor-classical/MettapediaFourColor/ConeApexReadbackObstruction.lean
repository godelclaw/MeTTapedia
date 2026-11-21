import MettapediaFourColor.PentagonalConeColouring
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# One-apex compaction loses a genuine conical boundary constraint

The radius-two pentagonal cone and a fan on the same ten ordered ports
are both colourable. A complete fan colouring nevertheless has no
pointwise readback to the cone. Two adjacent inner vertices would each
be forced to colour zero. This excludes fixed-field reconstruction for
that replacement; compatible exterior recolouring remains a separate
question.
-/
namespace FourColor.ConeApexReadbackObstruction

open SimpleGraph TriangularColourFlux
open PentagonalConeColouring (Sector Vertex site Arc)

noncomputable section

def radius : Vertex → ℕ
  | none => 0
  | some (_,i,j) => i + j + 1

abbrev DiskVertex := {v : Vertex // radius v ≤ 2}
def disk : SimpleGraph DiskVertex :=
  PentagonalConeColouring.graph.induce {v | radius v ≤ 2}

def inner (k : Sector) : DiskVertex := ⟨site k 1 0,by simp [radius,site]⟩
def corner (k : Sector) : DiskVertex := ⟨site k 2 0,by simp [radius,site]⟩
def middle (k : Sector) : DiskVertex := ⟨site k 1 1,by simp [radius,site]⟩

def boundary (i : Fin 10) : DiskVertex :=
  if i.val % 2 = 0 then corner ⟨i.val / 2,by omega⟩
  else middle ⟨i.val / 2,by omega⟩

theorem source_colourable : Nonempty (disk.Coloring Colour) :=
  ⟨.mk (fun v => PentagonalConeColouring.colouring false v.val)
    (fun edge => (PentagonalConeColouring.colouring false).valid edge)⟩

private theorem forced_zero (x : Colour) (one : x ≠ 1) (two : x ≠ 2) (three : x ≠ 3) :
    x = 0 := by fin_cases x <;> simp_all

theorem obstruction (C : disk.Coloring Colour)
    (c1 : C (corner 1) = 1) (c2 : C (corner 2) = 1)
    (m0 : C (middle 0) = 2) (m1 : C (middle 1) = 3) (m2 : C (middle 2) = 2) : False := by
  have firstCorner : disk.Adj (inner 1) (corner 1) := Or.inl (Arc.horizontal 1 1 0)
  have firstLeft : disk.Adj (inner 1) (middle 0) := Or.inl (Arc.horizontal 0 0 1)
  have firstRight : disk.Adj (inner 1) (middle 1) := Or.inl (Arc.vertical 1 1 0)
  have secondCorner : disk.Adj (inner 2) (corner 2) := Or.inl (Arc.horizontal 2 1 0)
  have secondLeft : disk.Adj (inner 2) (middle 1) := Or.inl (Arc.horizontal 1 0 1)
  have secondRight : disk.Adj (inner 2) (middle 2) := Or.inl (Arc.vertical 2 1 0)
  have adjacent : disk.Adj (inner 1) (inner 2) := Or.inl (Arc.diagonal 1 0 0)
  have a1 := C.valid firstCorner
  have a2 := C.valid firstLeft
  have a3 := C.valid firstRight
  have b1 := C.valid secondCorner
  have b2 := C.valid secondLeft
  have b3 := C.valid secondRight
  rw [c1] at a1
  rw [m0] at a2
  rw [m1] at a3 b2
  rw [c2] at b1
  rw [m2] at b3
  have first := forced_zero (C (inner 1)) a1 a2 a3
  have second := forced_zero (C (inner 2)) b1 b3 b2
  exact C.valid adjacent (first.trans second.symm)

abbrev FanVertex := Option (Fin 10)

def fan : SimpleGraph FanVertex where
  Adj
    | none, none => False
    | none, some _ | some _, none => True
    | some i, some j => (cycleGraph 10).Adj i j
  symm := ⟨by rintro (_ | i) (_ | j) edge <;> first | exact edge | exact edge.symm⟩
  loopless := ⟨by
    rintro (_ | i) edge
    · exact edge
    · exact (cycleGraph 10).loopless.irrefl i edge⟩

instance : DecidableRel fan.Adj := by
  rintro (_ | i) (_ | j) <;> dsimp only [fan] <;> infer_instance

def value : FanVertex → Colour
  | none => 0
  | some i => if i.val % 2 = 0 then 1 else if i = 3 then 3 else 2

theorem proper : ∀ u v, fan.Adj u v → value u ≠ value v := by decide +kernel
def colouring : fan.Coloring Colour := .mk value (fun edge => proper _ _ edge)

theorem no_readback : ¬ ∃ C : disk.Coloring Colour,
    ∀ i, C (boundary i) = colouring (some i) := by
  rintro ⟨C,same⟩
  apply obstruction C
  · exact same 2
  · exact same 4
  · exact same 1
  · exact same 3
  · exact same 5

end
end FourColor.ConeApexReadbackObstruction
