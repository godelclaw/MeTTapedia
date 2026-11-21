import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

/-! The six oriented unit steps of the integer triangular lattice. -/
namespace FourColor.TriangularDirections

def vector : ZMod 6 → ℤ × ℤ :=
  ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

theorem opposite (i : ZMod 6) : vector (i+3) = -vector i := by
  revert i
  decide

theorem triangle (i : ZMod 6) : vector i + vector (i+4) + vector (i+2) = 0 := by
  revert i
  decide

theorem injective : Function.Injective vector := by decide

end FourColor.TriangularDirections
