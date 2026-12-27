import Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanentEvaluation

/-!
# Binary and odd-scale integral lower bounds by covering the invertible matrices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
open Finset FrameCount
open scoped Classical

variable {n : ℕ} {T : Type*} [Fintype T]

noncomputable section

abbrev F := ZMod 2

theorem determinant (x : Array2 n F) :
    (Matrix.of x).det = ∑ u : Equiv.Perm (Fin n), ∏ i, x i (u i) := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  refine sum_congr rfl fun u _ => ?_
  have e : (((Equiv.Perm.sign u : ℤˣ) : ℤ) : F) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign u) with a|a <;> rw [a] <;> decide
  rw [e,one_mul]
  rfl

theorem cover {d : F} {c : T → F} {A : T → Array2 n F}
    (h : Formula d c A) (a : d ≠ 0) : Covers (fun t i => form (A t i)) := by
  intro x hx
  have det : IsUnit (Matrix.of x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hx)
  have e := expansion h x
  rw [← determinant] at e
  have b := exists_ne_zero_of_sum_ne_zero (show
      ∑ t, c t * ∏ i, form (A t i) (x i) ≠ 0 from e ▸ mul_ne_zero a det.ne_zero)
  obtain ⟨t,_,p⟩ := b
  exact ⟨t,fun i => (prod_ne_zero_iff.mp (right_ne_zero_of_mul p)) i (mem_univ _)⟩

theorem binary_floor {d : F} {c : T → F} {A : T → Array2 n F}
    (h : Formula d c A) (a : d ≠ 0) : 2^n - n ≤ Fintype.card T :=
  FrameCount.lower (cover h a) (by simp [Vec])

theorem cast_formula {d : ℤ} {c : T → ℤ} {A : T → Array2 n ℤ}
    (h : Formula d c A) (R : Type*) [CommRing R] :
    Formula (d : R) (fun t => (c t : R)) (fun t i j => (A t i j : R)) := by
  intro u
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_ite,Int.cast_zero] using
    congrArg (Int.cast : ℤ → R) (h u)

theorem odd_floor {d : ℤ} {c : T → ℤ} {A : T → Array2 n ℤ}
    (h : Formula d c A) (a : Odd d) : 2^n - n ≤ Fintype.card T := by
  apply binary_floor (cast_formula h F)
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨m,rfl⟩ := a
  norm_num

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
