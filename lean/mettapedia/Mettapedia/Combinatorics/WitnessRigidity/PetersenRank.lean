import Mettapedia.Combinatorics.WitnessRigidity.PetersenSmith
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-!
# Characteristic dependence of the Petersen spoke cut

A single integral certificate gives a rank computation over every field.
The test for characteristic five comes first because five divides all
three nonunit positive factors.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Petersen
open Matrix Finset

/-- An integral diagonal equivalence works under any scalar change. -/
theorem rank_change {I : Type*} [Fintype I] [DecidableEq I]
    {A U V : Matrix I I ℤ} {d : I → ℤ}
    (hu : IsUnit U.det) (hv : IsUnit V.det) (eq : U * A * V = diagonal d)
    {R : Type*} [CommRing R] (f : ℤ →+* R) :
    (f.mapMatrix A).rank = (diagonal fun i => f (d i)).rank := by
  have a := hu.map f
  have b := hv.map f
  rw [RingHom.map_det] at a b
  have e := congrArg f.mapMatrix eq
  rw [map_mul, map_mul, RingHom.mapMatrix_apply (M := diagonal d),
    diagonal_map (map_zero f)] at e
  rw [← e, rank_mul_eq_left_of_isUnit_det _ _ b, rank_mul_eq_right_of_isUnit_det _ _ a]

theorem rank_factors (R : Type*) [CommRing R] :
    (incidence R).rank = (diagonal fun i => (factors i : R)).rank := by
  obtain ⟨_, _, u, v, eq⟩ := smith
  have h : (Int.castRingHom R).mapMatrix (incidence ℤ) = incidence R := by
    ext i j
    simp [incidence]
  rw [← h]
  exact rank_change u v eq (Int.castRingHom R)

def count (K : Type*) [Field K] [DecidableEq K] :=
  if (5 : K) = 0 then 24 else if (2 : K) = 0 then 26 else 27

theorem support_iff (K : Type*) [Field K] [DecidableEq K] (i : Idx) :
    (factors i : K) ≠ 0 ↔ i.val < count K := by
  have ten : (10 : K) = 2 * 5 := by norm_num
  by_cases a : (5 : K) = 0
  · simp [factors, count, ten, a]
  by_cases b : (2 : K) = 0
  · simp only [factors, count, a, b, ite_false, ite_true, Int.cast_ite,
      Int.cast_one, Int.cast_zero, Int.cast_ofNat, ten, zero_mul]
    split_ifs <;> simp_all
    omega
  · have c : (10 : K) ≠ 0 := ten.symm ▸ mul_ne_zero b a
    simp only [factors, count, a, b, ite_false, Int.cast_ite, Int.cast_one,
      Int.cast_zero, Int.cast_ofNat]
    split_ifs <;> simp_all <;> omega

theorem field_rank (K : Type*) [Field K] [DecidableEq K] :
    (incidence K).rank = if (5 : K) = 0 then 24 else if (2 : K) = 0 then 26 else 27 := by
  rw [rank_factors, rank_diagonal, Fintype.card_subtype]
  have h : (univ.filter fun i : Idx => (factors i : K) ≠ 0) =
      univ.filter fun i : Idx => i.val < count K :=
    filter_congr fun i _ => support_iff K i
  rw [h, Fin.card_filter_val_lt]
  exact min_eq_right (by unfold count; split_ifs <;> decide)

end Mettapedia.Combinatorics.WitnessRigidity.Petersen
