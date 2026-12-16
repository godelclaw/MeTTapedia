import Mettapedia.Combinatorics.WitnessRigidity.Encoded
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Weighted fibres of additive constraints

The check values live in any commutative additive monoid. The coefficients
live in any commutative semiring. The single product below describes all
target weights at once and composes by multiplication on disjoint blocks.
When the check values form a group, multiplication by one more factor is
a two-term recurrence.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {J R G : Type*} [DecidableEq J] [CommSemiring R] {U V z : Finset J}

open AddMonoidAlgebra

def localMass (U : Finset J) (w : J → F → R) (z : Finset J) : R :=
  ∏ j ∈ U, w j (bit F j z)

theorem localMass_split (hz : z ⊆ U) (w : J → F → R) :
    localMass U w z = (∏ j ∈ z, w j 1) * ∏ j ∈ U \ z, w j 0 := by
  have he (j) : w j (bit F j z) = if j ∈ z then w j 1 else w j 0 := by
    by_cases h : j ∈ z <;> simp [bit,h]
  unfold localMass
  simp_rw [he]
  rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr hz,sdiff_eq_filter]

theorem localMass_total (U : Finset J) (w : J → F → R) :
    (∑ z ∈ U.powerset, localMass U w z) = ∏ j ∈ U, (w j 1 + w j 0) := by
  rw [prod_add]
  exact sum_congr rfl fun _ hz => localMass_split (mem_powerset.mp hz) w

section Monoid
variable [AddCommMonoid G]

/-- At each label add either its check column or zero to the state. -/
noncomputable def enumerator (U : Finset J) (c : J → G) (w : J → F → R) :
    AddMonoidAlgebra R G :=
  ∏ j ∈ U, (single (c j) (w j 1) + single 0 (w j 0))

theorem enumerator_union (h : Disjoint U V) (c : J → G) (w : J → F → R) :
    enumerator (U ∪ V) c w = enumerator U c w * enumerator V c w :=
  prod_union h

theorem single_prod (U : Finset J) (c : J → G) (v : J → R) :
    (∏ j ∈ U, single (c j) (v j) : AddMonoidAlgebra R G) =
      single (∑ j ∈ U, c j) (∏ j ∈ U, v j) := by
  induction U using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,prod_empty,one_def]
  | insert j U h ih =>
    rw [prod_insert h, sum_insert h, prod_insert h, ih, single_mul_single]

theorem enumerator_expand (U : Finset J) (c : J → G) (w : J → F → R) :
    enumerator U c w =
      ∑ z ∈ U.powerset, single (∑ j ∈ z, c j) (localMass U w z) := by
  rw [enumerator,prod_add]
  apply sum_congr rfl
  intro z hz
  rw [single_prod, single_prod, single_mul_single, sum_const_zero, add_zero,
    localMass_split (mem_powerset.mp hz)]

/-- Interpret a coefficient as the exact partition function on one fibre. -/
theorem enumerator_coeff [DecidableEq G] (U : Finset J) (c : J → G) (w : J → F → R)
    (a : G) : (enumerator U c w).coeff a =
      ∑ z ∈ U.powerset with (∑ j ∈ z, c j) = a, localMass U w z := by
  rw [enumerator_expand, coeff_sum, Finsupp.finsetSum_apply, sum_filter]
  exact sum_congr rfl fun _ _ => by rw [coeff_single, Finsupp.single_apply]

end Monoid

omit [DecidableEq J] in
theorem enumerator_empty [AddCommMonoid G] [DecidableEq G] (c : J → G) (w : J → F → R)
    (a : G) : (enumerator ∅ c w).coeff a = if 0 = a then 1 else 0 := by
  rw [enumerator, prod_empty,one_def,coeff_single,Finsupp.single_apply]

theorem enumerator_step [AddCommGroup G] {j : J} (hj : j ∉ U)
    (c : J → G) (w : J → F → R) (a : G) :
    (enumerator (insert j U) c w).coeff a =
      w j 0 * (enumerator U c w).coeff a +
      w j 1 * (enumerator U c w).coeff (a - c j) := by
  unfold enumerator
  rw [prod_insert hj, add_mul, coeff_add, Finsupp.add_apply, coeff_single_mul_apply,
    coeff_single_mul_apply, neg_zero, zero_add, sub_eq_neg_add, add_comm]

end Mettapedia.Combinatorics.WitnessRigidity
