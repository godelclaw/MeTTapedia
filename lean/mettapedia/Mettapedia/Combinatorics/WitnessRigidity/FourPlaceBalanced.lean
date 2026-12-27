import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceTable

/-!
# The equations from balanced lists of images
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

def squareAt (i : Index) :=
  let (a,b,c,d) := quad i
  square (perm a) (perm b) (perm c) (perm d)

def faceAt (i : Letter) :=
  let (a,b,c,d,e,f) := six i
  face (perm a) (perm b) (perm c) (perm d) (perm e) (perm f)

theorem squares : ∀ i, squareAt i := by
  unfold squareAt square
  decide +kernel

theorem faces : ∀ i, faceAt i := by
  unfold faceAt face
  decide +kernel

theorem left_square (p : Perm Letter) {a b c d : Perm Letter} (h : square a b c d) :
    square (p*a) (p*b) (p*c) (p*d) := by
  constructor
  · have eq (a : Perm Letter) : parity (p*a) = parity p * parity a := by
      simp [parity]
    simp only [eq]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (parity p) (parity b),h.1]
  intro i
  simpa using (h.2 i).map p

theorem left_face (p : Perm Letter) {a b c d e f : Perm Letter} (h : face a b c d e f) :
    face (p*a) (p*b) (p*c) (p*d) (p*e) (p*f) := by
  constructor
  · have eq (a : Perm Letter) : parity (p*a) = parity p * parity a := by
      simp [parity]
    simp only [eq]
    linear_combination parity p ^ 3 * h.1
  intro i
  simpa using (h.2 i).map p

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
