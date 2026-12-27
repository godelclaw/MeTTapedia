import Mettapedia.Combinatorics.WitnessRigidity.IdealLossExact

/-!
# Sharp ranks for two-, three- and four-subset tests in characteristic three
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ} {q : ℕ → ℕ} {n k : ℕ} {f : ℕ → ℕ}

open CoreMinor
variable [Fintype Y] [DecidableEq Y] [CharP K 3]

theorem odd : (2 : K) ≠ 0 := by
  intro h
  have e : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [show (3 : K) = 2+1 by norm_num,h,zero_add] at e
  exact one_ne_zero e

theorem four_bound (B : D → Y → K) (size : Fintype.card Y = 4 + Fintype.card D) :
    (matrix 2 B).rank ≤ total 2 (Fintype.card D) four :=
  upper B (by simp) size (CharP.cast_eq_zero K 3) (four_loss odd) four_match

theorem four_sharp :
    (matrix 2 (systematic (generic K (D := D) (V := Fin 4)))).rank =
      total 2 (Fintype.card D) four :=
  attained D (by simp) (CharP.cast_eq_zero K 3) (four_loss odd) four_match
    (four_profile odd)


theorem six_bound (B : D → Y → K) (size : Fintype.card Y = 6 + Fintype.card D) :
    (matrix 3 B).rank ≤ total 3 (Fintype.card D) six :=
  upper B (by simp) size (CharP.cast_eq_zero K 3) (six_loss odd) six_match

theorem six_sharp :
    (matrix 3 (systematic (generic K (D := D) (V := Fin 6)))).rank =
      total 3 (Fintype.card D) six :=
  attained D (by simp) (CharP.cast_eq_zero K 3) (six_loss odd) six_match
    (six_profile odd)


theorem eight_bound (B : D → Y → K) (size : Fintype.card Y = 8 + Fintype.card D) :
    (matrix 4 B).rank ≤ total 4 (Fintype.card D) eight :=
  upper B (by simp) size (CharP.cast_eq_zero K 3) (eight_loss odd) eight_match

theorem eight_sharp :
    (matrix 4 (systematic (generic K (D := D) (V := Fin 8)))).rank =
      total 4 (Fintype.card D) eight :=
  attained D (by simp) (CharP.cast_eq_zero K 3) (eight_loss odd) eight_match
    (eight_profile odd)

theorem eighteen (B : Fin 12 → Fin 18 → K) : (matrix 3 B).rank ≤ 612 := by
  have h := six_bound B (by simp)
  rwa [Fintype.card_fin,show total 3 12 six = 612 by decide +kernel] at h

theorem twenty_four (B : Fin 16 → Fin 24 → K) : (matrix 4 B).rank ≤ 6714 := by
  have h := eight_bound B (by simp)
  rwa [Fintype.card_fin,show total 4 16 eight = 6714 by decide +kernel] at h

theorem realized :
    (matrix 4 (systematic (generic K (D := Fin 16) (V := Fin 8)))).rank = 6714 := by
  rw [eight_sharp,Fintype.card_fin]
  decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
