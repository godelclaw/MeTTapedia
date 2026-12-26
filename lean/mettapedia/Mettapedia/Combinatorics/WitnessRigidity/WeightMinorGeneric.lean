import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorTests
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Generic and specialized monomials

The source is the field of rational functions over the rationals.
Testing one variable at zero and the others at one distinguishes
all subset products. This evaluation takes place in the polynomial
ring, before any division.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

abbrev Poly (k : ℕ) := MvPolynomial (Var k) ℚ
abbrev Source (k : ℕ) := FractionRing (Poly k)

noncomputable def generic (k : ℕ) (u : Var k) : Source k :=
  algebraMap (Poly k) (Source k) (MvPolynomial.X u)

variable {k : ℕ}

theorem generic_nonzero (k : ℕ) (u : Var k) : generic k u ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Poly k) (Source k))).mpr
    (MvPolynomial.X_ne_zero u)

theorem generic_regular (size : 2 ≤ k) : Regular (generic k) := by
  let m := algebraMap (Poly k) (Source k)
  let v : Var k → ℚ := fun _ => 2
  have inj := IsFractionRing.injective (Poly k) (Source k)
  have ne : generic k none ≠ 1 := by
    intro e
    have h : m (MvPolynomial.X none) = m 1 := e.trans (map_one m).symm
    have bad := congrArg (MvPolynomial.eval v) (inj h)
    norm_num [v] at bad
  refine ⟨ne, ?_⟩
  rw [dense_det ne (by omega)]
  apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ne))
  intro e
  have h : m (MvPolynomial.X none + (k : Poly k) - 1) = m 0 := by
    rw [map_sub, map_add, map_natCast, map_one, map_zero]
    exact e
  have bad := congrArg (MvPolynomial.eval v) (inj h)
  simp [v] at bad
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  linarith

theorem generic_faithful (k : ℕ) : Faithful (generic k) := by
  intro S T eq
  unfold product generic at eq
  rw [← map_prod, ← map_prod] at eq
  have pol := IsFractionRing.injective (Poly k) (Source k) eq
  ext i
  let v : Var k → ℚ := fun j => if j = some i then 0 else 1
  have same := congrArg (MvPolynomial.eval v) pol
  simp only [map_prod, MvPolynomial.eval_X, v, Option.some.injEq] at same
  simpa [prod_ite_eq'] using congrArg (fun y : ℚ => y = 0) same

theorem generic_tests (size : 2 ≤ k) (even : Even k) : Tests (generic k) :=
  passes size even (generic_regular size) (generic_faithful k)

theorem generic_keeps {K : Type*} [Field K] {y : Var k → K}
    (size : 2 ≤ k) (even : Even k) (nz : ∀ i, y (some i) ≠ 0)
    (h : Keeps (generic k) y) : Faithful y :=
  (h.tests (generic_tests size even)).faithful size even nz

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
