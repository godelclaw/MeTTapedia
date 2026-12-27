import Mettapedia.Combinatorics.WitnessRigidity.CutGapExtension

/-!
# What can an arbitrary expression recover from a shared set of constants?

An observer that vanishes on triple products of centered inputs
reads any triple as a linear combination of readings of proper
subproducts. No multiplicativity of the centering map is needed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
open Finset Module Submodule PrefixRank CutGap
open scoped Classical

variable {K A R I U : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {π : R →ₗ[K] K} {τ : R →ₗ[K] A}

theorem center_zero (unit : π 1 = 1) (x : R) :
    π (x - algebraMap K R (π x)) = 0 := by
  rw [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,unit,smul_eq_mul,mul_one,sub_self]

theorem reduce (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    (x y z : R) :
    τ (x*y*z) = π x • τ (y*z) + π y • τ (x*z) + π z • τ (x*y) -
      (π x * π y) • τ z - (π x * π z) • τ y - (π y * π z) • τ x := by
  let c (a : R) := a - algebraMap K R (π a)
  have e : x*y*z = c x * c y * c z +
      π x • (y*z) + π y • (x*z) + π z • (x*y) -
      (π x * π y) • z - (π x * π z) • y - (π y * π z) • x +
      (π x * π y * π z) • (1 : R) := by
    simp only [c,Algebra.smul_def,map_mul]
    ring
  have t : τ (c x * c y * c z) = 0 :=
    test _ _ _ (center_zero unit _) (center_zero unit _) (center_zero unit _)
  rw [e]
  simp only [map_add,map_sub,map_smul,t,zero,smul_zero,zero_add,add_zero]

theorem triple_closed (unit : π 1 = 1) (test : Cubic π τ) (zero : τ 1 = 0)
    {V : Submodule K A} {x y z : R}
    (hx : τ x ∈ V) (hy : τ y ∈ V) (hz : τ z ∈ V)
    (hxy : τ (x*y) ∈ V) (hxz : τ (x*z) ∈ V) (hyz : τ (y*z) ∈ V) :
    τ (x*y*z) ∈ V := by
  rw [reduce unit test zero]
  exact V.sub_mem (V.sub_mem (V.sub_mem
    (V.add_mem (V.add_mem (V.smul_mem _ hyz) (V.smul_mem _ hxz)) (V.smul_mem _ hxy))
    (V.smul_mem _ hz)) (V.smul_mem _ hy)) (V.smul_mem _ hx)

end Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
