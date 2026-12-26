import Mettapedia.Combinatorics.WitnessRigidity.ColourCutPlanes

/-!
# The point-line graph of the binary projective plane

Vertices 0 through 6 are points, encoded by their index plus one.
Vertices 7 through 13 are lines, encoded by their index minus six.
The edge list is checked against the orthogonality definition.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
open DynamicCover

abbrev V := Fin 14

def side (m : ℕ) (v : V) := m.testBit v.val

def edges : Edges V :=
  [(0,8), (0,10), (0,12), (1,7), (1,10), (1,11), (2,9), (2,10), (2,13),
   (3,7), (3,8), (3,9), (4,8), (4,11), (4,13), (5,7), (5,12), (5,13),
   (6,9), (6,11), (6,12)]

def orthogonal (x y : ℕ) :=
  let z := x &&& y
  (z % 2 + z / 2 % 2 + z / 4 % 2) % 2 = 0

theorem incidence : ∀ i j : V, (i,j) ∈ edges ↔
    i.val < 7 ∧ 7 ≤ j.val ∧ orthogonal (i.val+1) (j.val-6) := by
  unfold orthogonal
  decide +kernel

abbrev Good := Proper (adj edges)

noncomputable def width (K : Type*) [Field K] (s : V → Bool) :=
  (flat K Good s).rank

theorem complement (K : Type*) [Field K] (s : V → Bool) :
    width K (!s ·) = width K s := by
  rw [width, flip, Matrix.rank_transpose, width]

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
