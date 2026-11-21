import MettapediaFourColor.TriangularDirections
import Mathlib.Tactic.Ring

/-! Lines perpendicular to the six oriented triangular-lattice steps. -/
namespace FourColor.TriangularLatticeLines

def lineCoefficients : ZMod 6 → ℤ × ℤ :=
  ![(0,1),(1,0),(1,1),(0,1),(1,0),(1,1)]

def heightCoefficients : ZMod 6 → ℤ × ℤ :=
  ![(1,0),(0,1),(0,1),(-1,0),(0,-1),(1,0)]

def line (i : ZMod 6) (p : ℤ × ℤ) : ℤ :=
  (lineCoefficients i).1*p.1 + (lineCoefficients i).2*p.2

def height (i : ZMod 6) (p : ℤ × ℤ) : ℤ :=
  (heightCoefficients i).1*p.1 + (heightCoefficients i).2*p.2

theorem line_vector (i : ZMod 6) : line i (TriangularDirections.vector i) = 0 := by
  revert i
  decide

theorem height_vector (i : ZMod 6) : height i (TriangularDirections.vector i) = 1 := by
  revert i
  decide

theorem line_add (i : ZMod 6) (p q : ℤ × ℤ) : line i (p+q) = line i p + line i q := by
  change (lineCoefficients i).1*(p.1+q.1) + (lineCoefficients i).2*(p.2+q.2) = _
  unfold line
  ring

theorem height_add (i : ZMod 6) (p q : ℤ × ℤ) : height i (p+q) = height i p + height i q := by
  change (heightCoefficients i).1*(p.1+q.1) + (heightCoefficients i).2*(p.2+q.2) = _
  unfold height
  ring

theorem line_step (i : ZMod 6) (p : ℤ × ℤ) :
    line i (p + TriangularDirections.vector i) = line i p := by
  rw [line_add,line_vector,add_zero]

theorem height_step (i : ZMod 6) (p : ℤ × ℤ) :
    height i (p + TriangularDirections.vector i) = height i p + 1 := by
  rw [height_add,height_vector]

end FourColor.TriangularLatticeLines
