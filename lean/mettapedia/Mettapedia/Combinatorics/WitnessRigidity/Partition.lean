import Mettapedia.Combinatorics.WitnessRigidity.Convolution
import Mettapedia.Combinatorics.WitnessRigidity.Substitution
import Mettapedia.Combinatorics.WitnessRigidity.SliceCount

/-!
# From physical models to coefficients

An injective copy expansion preserves the weighted sum after substitution.
Weights on labels outside U supply a single scalar for the pinned bits.
A ternary slice is reached by reading one coefficient in a three-state product.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J R : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [CommSemiring R] {D : CopyMap ι J} {U S z : Finset J} {a : F}
  {f : Finset ι → F} {A : Finset (Finset J)}

def models (f : Finset ι → F) := univ.filter fun x => f x ≠ 0

def partition (A : Finset (Finset J)) (w : J → F → R) : R :=
  ∑ z ∈ A, mass w z

def pins (U : Finset J) (w : J → F → R) : R :=
  ∏ j ∈ univ \ U, w j 0

theorem mass_local (hz : z ⊆ U) (w : J → F → R) :
    mass w z = pins U w * localMass U w z := by
  rw [mass, ← prod_sdiff (f := fun j => w j (bit F j z)) (subset_univ U)]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [bit, ite_eq_right (notMem_mono hz (mem_sdiff.mp hj).2)]

theorem partition_local (h : ∀ z ∈ A, z ⊆ U) (w : J → F → R) :
    partition A w = pins U w * ∑ z ∈ A, localMass U w z := by
  rw [partition,mul_sum]
  exact sum_congr rfl fun _ hz => mass_local (h _ hz) w

theorem partition_cube (U : Finset J) (w : J → F → R) :
    partition U.powerset w = pins U w * ∏ j ∈ U, (w j 1 + w j 0) := by
  rw [partition_local (U := U) (fun _ hz => mem_powerset.mp hz), localMass_total]

theorem partition_image (hi : Set.InjOn D.out (A : Set (Finset J))) (w : ι → F → R) :
    partition (A.image D.out) w = partition A (D.collect w) := by
  rw [partition, sum_image hi]
  exact sum_congr rfl fun z _ => D.pull w z

omit [Fintype J] in
theorem Encodes.models_eq (h : Encodes f D U A) :
    models f = A.image D.out := by
  ext x
  simp [models,h.eq]

theorem Encodes.partition_eq (h : Encodes f D U A) (w : ι → F → R) :
    partition (models f) w = partition A (D.collect w) := by
  rw [h.models_eq, partition_image _ w]
  exact fun _ hx _ hy => h.odd.injective (h.active _ hx) (h.active _ hy)

section Additive
variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

def fibre (U : Finset J) (c : J → G) (a : G) : Finset (Finset J) :=
  U.powerset.filter fun z => (∑ j ∈ z, c j) = a

theorem partition_fibre (U : Finset J) (c : J → G) (w : J → F → R) (a : G) :
    partition (fibre U c a) w = pins U w * (enumerator U c w).coeff a := by
  rw [enumerator_coeff]
  exact partition_local (fun _ hz => mem_powerset.mp (mem_filter.mp hz).1) w

end Additive

omit [Fintype J] in
theorem slice_eq_fibre (U S : Finset J) (a : F) :
    slice U S a = fibre U (fun j => bit F j S) a := by
  ext z
  simp only [slice, fibre, mem_filter, bit_sum, inter_comm S]

theorem Encodes.weighted (h : Encodes f D U (slice U S a)) (w : ι → F → R) :
    partition (models f) w = pins U (D.collect w) *
      (enumerator U (fun j => bit F j S) (D.collect w)).coeff a := by
  rw [h.partition_eq, slice_eq_fibre, partition_fibre]

theorem partition_one (A : Finset (Finset J)) :
    partition A (fun _ _ => (1 : R)) = A.card := by simp [partition,mass]

end Mettapedia.Combinatorics.WitnessRigidity
