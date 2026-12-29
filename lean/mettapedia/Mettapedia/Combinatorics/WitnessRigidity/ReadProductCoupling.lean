import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductRepair

/-!
# Repair of correlated donors with a common marginal law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I X Z : Type*} {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {U : Finset I} {f : (∀ i, B i) → ℝ} {c : I → ℝ} {i : I}

variable [Fintype I] {E : Finset (∀ i, B i)} {l : ℕ} {t : ℝ}

variable {J : Type*} [Fintype J] [Fintype X] [Nonempty X]
variable {A : J → X → (∀ i, B i)}
variable {value : (J → (∀ i, B i)) → ℝ} {a : ℝ}
variable {cost : J → (∀ i, B i) → (∀ i, B i) → ℝ}

/-- Each component has the original product marginal, with arbitrary
dependence across components. -/
def Marginals (A : J → X → (∀ i, B i)) :=
  ∀ j (f : (∀ i, B i) → ℝ), (𝔼 x, f (A j x)) = 𝔼 y, f y

/-- Each component pays a local price when changed. On the diagonal the
sum of all prices must fit into one edit budget. -/
structure Prices (value : (J → (∀ i, B i)) → ℝ)
    (cost : J → (∀ i, B i) → (∀ i, B i) → ℝ) (c : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  localBound : ∀ u v, value u - value v ≤ ∑ j, cost j (u j) (v j)
  total : ∀ x z, ∑ j, cost j x z ≤ edits c x z

omit [∀ i, Nonempty (B i)] [Nonempty X] in
theorem Prices.common (hp : Prices value cost c) (hm : Marginals A)
    (T : (∀ i, B i) → (∀ i, B i)) :
    (𝔼 x, value (fun j => A j x)) - (𝔼 x, value (fun j => T (A j x))) ≤
      𝔼 y, edits c y (T y) := by
  rw [← expect_sub_distrib]
  refine (expect_le_expect (fun x _ => hp.localBound (fun j => A j x)
    (fun j => T (A j x)))).trans ?_
  have he (j) : (𝔼 x, cost j (A j x) (T (A j x))) = 𝔼 y, cost j y (T y) :=
    hm j (fun y => cost j y (T y))
  rw [expect_sum_comm]
  simp_rw [he]
  rw [← expect_sum_comm]
  exact expect_le_expect (fun y _ => hp.total _ _)

/-- The donors need never simultaneously lie in the record. Apply the
same nearest-point map to every donor before testing soundness. -/
theorem Prices.gap (hp : Prices value cost c) (hm : Marginals A)
    (h : E.Nonempty) (hl : Fintype.card (∀ i, B i) ≤ 2^l * E.card)
    (ha : ∀ u, (∀ j, u j ∈ E) → value u ≤ a) (ht : 0 ≤ t) :
    t * ((𝔼 x, value (fun j => A j x)) - a) ≤ l * log 2 + ∑ i, (t*c i)^2/8 := by
  have he : (𝔼 x, value (fun j => repair c h (A j x))) ≤ a :=
    (expect_le_expect (fun x _ => ha _ (fun j => repair_mem c h (A j x)))).trans_eq
      (Fintype.expect_const _)
  exact (mul_le_mul_of_nonneg_left
    ((sub_le_sub_left he _).trans (hp.common hm (repair c h))) ht).trans
    (repair_cost hp.nonneg h hl ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
