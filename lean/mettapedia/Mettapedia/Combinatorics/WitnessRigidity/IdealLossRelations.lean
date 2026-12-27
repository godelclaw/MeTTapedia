import Mettapedia.Combinatorics.WitnessRigidity.IdealLossCore

/-!
# Transfer a nonsingular relation minor to all coefficient arrays
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ}

structure Relations (V D W : Type*) (t p : ℕ) where
  use : W → D
  base : W → Finset V
  size : ∀ i, (base i).card + p = t + 1

variable {W : Type*} [Fintype W]

def columns (u : Relations V D W t p) (B : D → V → R) :
    Matrix (Slice V t) W R :=
  of (fun J i => lift (B (u.use i)) (u.base i) J)

omit [Fintype D] [DecidableEq D] [Fintype V] [Fintype W] in
theorem map_columns (u : Relations V D W t p) (B : D → V → R) (f : R →+* K) :
    (columns u B).map f = columns u (fun i j => f (B i j)) := by
  ext J i
  exact map_lift _ _ _ _

omit [Fintype W] in
theorem zero (u : Relations V D W t p) (B : D → V → R)
    (n : Fintype.card V = 2*t+Fintype.card D) (ch : (p : R) = 0) :
    matrix t B * columns u B = 0 := by
  ext I w
  exact kernel B (u.use w) n _ (u.size w) ch I

theorem transfer [DecidableEq W] (u : Relations V D W t p) (B C : D → V → K)
    (c : W → Slice V t) (n : Fintype.card V = 2*t+Fintype.card D)
    (ch : (p : K) = 0) (unit : IsUnit ((columns u C).submatrix c id)) :
    (matrix t B).rank + Fintype.card W ≤ (Fintype.card V).choose t := by
  let X := fun i j => (MvPolynomial.X (i,j) : MvPolynomial (D × V) K)
  let g := algebraMap (MvPolynomial (D × V) K) (FieldOf K D V)
  let f := MvPolynomial.eval (Function.uncurry B)
  let k := MvPolynomial.eval (Function.uncurry C)
  have no : (p : MvPolynomial (D × V) K) = 0 := by
    simpa using congrArg (MvPolynomial.C (σ := D × V)) ch
  have h := rank_sum (zero u X n no) g (IsFractionRing.injective _ _) f k
  rw [map_matrix,map_columns,SubsetTest.size] at h
  have le := rank_submatrix_le (columns u C) c id
  rw [rank_of_isUnit _ unit] at le
  refine le_trans (Nat.add_le_add_left le _) ?_
  simpa [f,k,X] using h

theorem extend [DecidableEq W] {F : Type*} [Field F] [Algebra K F]
    (u : Relations V D W t p) (B : D → V → K) (C : D → V → F)
    (c : W → Slice V t) (n : Fintype.card V = 2*t+Fintype.card D)
    (ch : (p : K) = 0) (unit : IsUnit ((columns u C).submatrix c id)) :
    (matrix t B).rank + Fintype.card W ≤ (Fintype.card V).choose t := by
  rw [← EdgeRank.scalar_extension (matrix t B) (algebraMap K F),map_matrix]
  exact transfer u _ C c n (by simpa using congrArg (algebraMap K F) ch) unit

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
