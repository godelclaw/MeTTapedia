import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Fin

/-!
# A cofactor vector and its constant relations

Rows have one more entry than there are rows. Bordering the array
with a test row evaluates the signed vector of maximal minors.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

abbrev Row (r : ℕ) (R : Type*) := Fin (r+1) → R
abbrev ArrayM (r : ℕ) (R : Type*) := Matrix (Fin r) (Fin (r+1)) R

variable (A : ArrayM r R)

def border (x : Row r R) : Matrix (Fin (r+1)) (Fin (r+1)) R :=
  Matrix.of (Fin.cases x (fun i => A i))

@[simp] theorem border_zero (x : Row r R) : border A x 0 = x := rfl
@[simp] theorem border_succ (x : Row r R) (i : Fin r) :
    border A x i.succ = A i := by
  ext j
  simp [border]

variable [CommRing R]

def cof (j : Fin (r+1)) := (-1 : R)^j.val * (A.submatrix id j.succAbove).det

theorem evaluate (x : Row r R) : (border A x).det = x ⬝ᵥ cof A := by
  rw [det_succ_row_zero]
  unfold dotProduct
  apply sum_congr rfl
  intro j _
  have sub : (border A x).submatrix Fin.succ j.succAbove =
      A.submatrix id j.succAbove := by ext; simp
  rw [sub, border_zero, cof]
  ac_rfl

theorem annihilates (i : Fin r) : A i ⬝ᵥ cof A = 0 := by
  rw [← evaluate]
  exact det_zero_of_row_eq i.succ_ne_zero (by simp)

theorem read_cof (j : Fin (r+1)) :
    (border A (Pi.single j 1)).det = cof A j := by
  simp [evaluate]

def Full := ∃ j, cof A j ≠ 0

theorem full_of_border {x : Row r R} (h : (border A x).det ≠ 0) : Full A := by
  by_contra! no
  rw [evaluate] at h
  have eq : cof A = 0 := funext fun j => not_ne_iff.mp (fun hj => no ⟨j,hj⟩)
  simp [eq] at h

omit [CommRing R] in
theorem update_zero (x y : Row r R) : (border A x).updateRow 0 y = border A y := by
  ext i j
  cases i using Fin.cases <;> simp [Matrix.updateRow_apply]

theorem map_cof [CommRing S] (f : R →+* S) (j : Fin (r+1)) :
    f (cof A j) = cof (A.map f) j := by
  simp [cof, RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
