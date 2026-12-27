import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Detecting common factors by suppressing a variable

If a variable occurs in a divisor of a nonzero polynomial then
specializing that variable to zero changes the polynomial.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

abbrev Poly (σ K : Type*) [CommSemiring K] := MvPolynomial σ K

variable [Field K]

noncomputable def suppress (e : σ) : Poly σ K →+* Poly σ K :=
  (aeval (R := K) (fun j => if j = e then (0 : Poly σ K) else X j)).toRingHom

@[simp] theorem suppress_X (e j : σ) :
    suppress e (X j : Poly σ K) = if j = e then 0 else X j := by
  simp [suppress]

@[simp] theorem suppress_C (e : σ) (c : K) :
    suppress e (C c : Poly σ K) = C c := by simp [suppress]

theorem suppressed (e : σ) (p : Poly σ K) : e ∉ (suppress e p).vars := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add]
    exact fun h => (mem_union.mp (vars_add_subset _ _ h)).elim hp hq
  | mul_X p i hp =>
    rw [map_mul, suppress_X]
    split
    · simp
    · rename_i hi
      intro h
      rcases mem_union.mp (vars_mul _ _ h) with m | m
      · exact hp m
      · rw [vars_X] at m
        exact hi (mem_singleton.mp m).symm

theorem fixed_zero {e : σ} {g p : Poly σ K} (mem : e ∈ g.vars)
    (div : g ∣ p) (fixed : suppress e p = p) : p = 0 := by
  by_contra ne
  obtain ⟨q,rfl⟩ := div
  have no := suppressed e (g*q)
  rw [fixed, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq
    (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)] at no
  have := mem_vars_iff_degreeOf_ne_zero.mp mem
  omega

theorem uses_variable {g : Poly σ K} (ne : g ≠ 0) (nu : ¬ IsUnit g) : ∃ e, e ∈ g.vars := by
  by_contra! h
  have eq := vars_eq_empty_iff_eq_C.mp (eq_empty_of_forall_notMem h)
  have nz : coeff 0 g ≠ 0 := fun z => ne (by rw [eq,z,map_zero])
  exact nu (eq.symm ▸ (isUnit_iff_ne_zero.mpr nz).map (C : K →+* Poly σ K))

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
