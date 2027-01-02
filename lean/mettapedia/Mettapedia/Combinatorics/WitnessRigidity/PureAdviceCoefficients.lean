import Mettapedia.Combinatorics.WitnessRigidity.ScalarAdviceSharp

/-!
# Measuring second coefficients modulo first coefficients

A linear correction can be chosen freely because the desired
outputs have zero first coefficient. The product rule retains
the product of the first coefficients whatever the correction.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
open Finset Module Submodule PrefixRank CutGap ScalarAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

open Polynomial

def first : base K D →ₗ[K] D :=
  ((lcoeff D 1).restrictScalars K).comp (base K D).val.toLinearMap

def residual (T : D →ₗ[K] D) : base K D →ₗ[K] D := second - T.comp first

theorem residual_output (T : D →ₗ[K] D) (x : D) : residual T (output K x) = x := by
  have e : first (output K x) = 0 := by
    change (X^2 * C x).coeff 1 = 0
    rw [pow_two,mul_assoc,coeff_X_mul]
    simp
  simp [residual,e,observe]

theorem residual_one (T : D →ₗ[K] D) : residual T 1 = 0 := by
  have e : first (1 : base K D) = 0 := by
    change (1 : D[X]).coeff 1 = 0
    simp [coeff_one]
  simp [residual,vanish,e]

variable [Nontrivial D]

theorem first_product (x y : base K D) :
    first (x*y) = constant x • first y + constant y • first x := by
  change (x.val * y.val).coeff 1 =
    CutGap.scalar x • y.val.coeff 1 + CutGap.scalar y • x.val.coeff 1
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,scalar_spec,Algebra.smul_def,mul_comm]

theorem second_product (x y : base K D) :
    second (x*y) = constant x • second y + constant y • second x + first x * first y := by
  change (x.val * y.val).coeff 2 = CutGap.scalar x • y.val.coeff 2 +
    CutGap.scalar y • x.val.coeff 2 + x.val.coeff 1 * y.val.coeff 1
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,scalar_spec,Algebra.smul_def,mul_comm,add_right_comm]

theorem product (T : D →ₗ[K] D) (x y : base K D) :
    residual T (x*y) =
      constant x • residual T y + constant y • residual T x + first x * first y := by
  simp only [residual,LinearMap.sub_apply,LinearMap.comp_apply,first_product,second_product,
    map_add,map_smul,smul_sub]
  abel

theorem constant_zero {x : base K D} (hx : constant x = 0) (y : base K D) :
    constant (x*y) = 0 := by
  apply (algebraMap K D).injective
  change algebraMap K D (CutGap.scalar (x*y)) = _
  rw [← scalar_spec, map_zero (algebraMap K D)]
  change (x.val * y.val).coeff 0 = 0
  rw [mul_coeff_zero, X_dvd_iff.mp (divisible hx),zero_mul]

theorem tester (T : D →ₗ[K] D) : Cubic constant (residual T) := by
  intro x y z hx hy hz
  simp [residual,cubic x y z hx hy hz,first_product,constant_zero hx,hx,hy,hz]

end

end Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
