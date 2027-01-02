import Mettapedia.Combinatorics.WitnessRigidity.CutGapLower

/-!
# Two coefficient observations in a polynomial subalgebra

Over a field K and a nonzero commutative K-algebra D, take the
polynomials in D[X] with constant term in K. Only the degree-zero
term has to come from K. A triple product of elements with zero
scalar reading is invisible to the degree-two observer.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

open Polynomial
noncomputable section
variable {D : Type*} [CommRing D] [Algebra K D]

def base (K D : Type*) [Field K] [CommRing D] [Algebra K D] : Subalgebra K D[X] where
  carrier := {p | ∃ a : K, p.coeff 0 = algebraMap K D a}
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [coeff_add,ha,hb,map_add]⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,by rw [mul_coeff_zero,ha,hb,map_mul]⟩
  algebraMap_mem' := fun a => ⟨a,by simp [Polynomial.algebraMap_apply]⟩

def second : base K D →ₗ[K] D :=
  ((lcoeff D 2).restrictScalars K).comp (base K D).val.toLinearMap

def scalar (x : base K D) : K := x.property.choose

theorem scalar_spec (x : base K D) : x.val.coeff 0 = algebraMap K D (scalar x) :=
  x.property.choose_spec

variable [Nontrivial D]

def constant : base K D →ₗ[K] K where
  toFun := scalar
  map_add' x y := by
    apply (algebraMap K D).injective
    rw [map_add,← scalar_spec,← scalar_spec,← scalar_spec]
    exact coeff_add _ _ _
  map_smul' a x := by
    apply (algebraMap K D).injective
    simp only [RingHom.id_apply, smul_eq_mul, map_mul, ← scalar_spec]
    change (a • x.val).coeff 0 = _
    rw [Polynomial.coeff_smul,Algebra.smul_def]

theorem divisible {x : base K D} (h : constant x = 0) : X ∣ x.val := by
  change scalar x = 0 at h
  rw [X_dvd_iff,scalar_spec,h,map_zero]

theorem cubic : Cubic (constant (K := K) (D := D)) second := by
  intro x y z hx hy hz
  change (x.val * y.val * z.val).coeff 2 = 0
  obtain ⟨s,hs⟩ := divisible hx
  obtain ⟨t,ht⟩ := divisible hy
  rw [hs,ht,show X * s * (X * t) * z.val = X ^ 2 * (s * t * z.val) by ring,
    coeff_X_pow_mul _ 2 0,mul_coeff_zero,(X_dvd_iff.mp (divisible hz)),mul_zero]

end

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
