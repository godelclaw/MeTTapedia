import Mettapedia.Combinatorics.WitnessRigidity.Affine
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Complex.Basic

/-!
# Uniform signs with parity fixed

The conditional average of a separable function splits into two
products, its constant and full-parity coefficients.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {J : Type*} [Fintype J]

def spin (K : Type*) [Ring K] (x : Bool) : K := if x then -1 else 1

@[simp] theorem spin_xor (K : Type*) [Ring K] (x y : Bool) :
    spin K (x ^^ y) = spin K x * spin K y := by
  cases x <;> cases y <;> simp [spin]

@[simp] theorem spin_sq (K : Type*) [Ring K] (x : Bool) : spin K x * spin K x = 1 := by
  cases x <;> simp [spin]

def productBit (x : J → Bool) : Bool := decide (∏ j, spin F (x j) ≠ 1)

theorem spin_product (x : J → Bool) (K : Type*) [CommRing K] :
    spin K (productBit x) = ∏ j, spin K (x j) := by
  have two (T : Finset J) : ∃ b, (∏ j ∈ T, spin F (x j)) = spin F b ∧
      (∏ j ∈ T, spin K (x j)) = spin K b := by
    classical
    induction T using Finset.induction_on with
    | empty => exact ⟨false,by simp [spin],by simp [spin]⟩
    | @insert i T hi ih =>
      obtain ⟨b,e,f⟩ := ih
      exact ⟨x i ^^ b,by rw [prod_insert hi,e,spin_xor],by rw [prod_insert hi,f,spin_xor]⟩
  obtain ⟨b,p,q⟩ := two univ
  unfold productBit
  rw [p,q,show decide (spin F b ≠ 1) = b by cases b <;> decide]

abbrev Masks (J : Type*) [Fintype J] := {y : J → Bool // ∏ j, spin F (y j) = 1}

instance masksNonempty : Nonempty (Masks J) := ⟨⟨fun _ => false,by simp [spin]⟩⟩

variable [DecidableEq J]

theorem independent {A : J → Type*} [∀ j, Fintype (A j)] (q : ∀ j, A j → ℂ) :
    (𝔼 x : ∀ j, A j, ∏ j, q j (x j)) = ∏ j, 𝔼 b, q j b := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

theorem masks_sum (g : (J → Bool) → ℂ) :
    (∑ x : J → Bool, (1 + ∏ j, spin ℂ (x j)) * g x) =
      2 * ∑ x : Masks J, g x.val := by
  let T := univ.filter (fun x : J → Bool => ∏ j, spin F (x j) = 1)
  have eq : ∑ x ∈ T, g x = ∑ x : Masks J, g x.val :=
    sum_subtype (p := fun x : J → Bool => ∏ j, spin F (x j) = 1) T
      (fun x => mem_filter.trans (and_iff_right (mem_univ _))) g
  rw [← eq, mul_sum]
  unfold T
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [← spin_product]
  by_cases h : ∏ j, spin F (x j) = 1 <;> simp [productBit,h] <;> norm_num [spin]

theorem masks_size [Nonempty J] :
    (Fintype.card (J → Bool) : ℂ) = 2 * Fintype.card (Masks J) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have eq : (∑ x : J → Bool, ∏ i, spin ℂ (x i)) = 0 := by
    classical
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun _ : J => spin ℂ)]
    exact prod_eq_zero (mem_univ j) (by simp [spin])
  simpa only [mul_one,sum_add_distrib,eq,add_zero,sum_const,nsmul_eq_mul,card_univ]
    using masks_sum (J := J) (fun _ => 1)

theorem masks_average [Nonempty J] (q : J → Bool → ℂ) :
    (𝔼 x : Masks J, ∏ j, q j (x.val j)) =
      (∏ j, 𝔼 b, q j b) + (∏ j, 𝔼 b, spin ℂ b * q j b) := by
  rw [← independent (A := fun _ => Bool) q,← independent (A := fun _ => Bool)
    (fun j b => spin ℂ b * q j b),← expect_add_distrib]
  simp_rw [prod_mul_distrib,← one_add_mul]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,masks_sum,masks_size]
  rw [mul_div_mul_left _ _ (two_ne_zero' ℂ)]

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
