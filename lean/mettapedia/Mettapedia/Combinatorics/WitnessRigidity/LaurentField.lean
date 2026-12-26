import Mettapedia.Combinatorics.WitnessRigidity.LaurentSigns
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# From matrix rank to a common Laurent relation

The matrix is over the fraction field of the rational group algebra.
All entries have coefficient one. We clear a single denominator for
the column relation, then move each coefficient to start at zero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Matrix
open scoped nonZeroDivisors

variable {Γ I R : Type*} [AddCommGroup Γ]

abbrev Frac (Γ : Type*) [AddCommGroup Γ] := FractionRing (Pol Γ)

noncomputable def term (u : Γ) : Frac Γ := algebraMap (Pol Γ) (Frac Γ) (X u)

noncomputable def matrix (u : R → I → Γ) := Matrix.of fun r i => term (u r i)

theorem term_add (a b : Γ) : term (a+b) = term a * term b := by
  rw [term, X_add, map_mul, term, term]

theorem term_ne (a : Γ) : term a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Pol Γ) (Frac Γ))).mpr (X_ne a)

theorem term_injective : Function.Injective (term : Γ → Frac Γ) :=
  (IsFractionRing.injective (Pol Γ) (Frac Γ)).comp X_injective

theorem term_ratio {a b d : Γ} (e : a - b = d) : term a = term d * term b := by
  rw [← term_add, ← e, sub_add_cancel]

variable [Fintype I] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem polynomial_relation (u : R → I → Γ) (low : (matrix u).rank < Fintype.card I) :
    ∃ c : I → Pol Γ, (∀ r, Solves c (u r)) ∧ ∃ i, c i ≠ 0 := by
  have dep : ¬ LinearIndependent (Frac Γ) (matrix u).col := by
    intro li
    rw [rank_eq_finrank_span_cols, finrank_span_eq_card li] at low
    exact lt_irrefl _ low
  obtain ⟨v, h, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Pol Γ)⁰ v
  have repr (j) : ∃ p : Pol Γ, algebraMap (Pol Γ) (Frac Γ) p =
      algebraMap (Pol Γ) (Frac Γ) b.val * v j := by
    rw [← Algebra.smul_def]
    exact hb j
  choose c hc using repr
  refine ⟨c, fun r => ?_, i, fun z => ?_⟩
  · apply IsFractionRing.injective (Pol Γ) (Frac Γ)
    have e := congrFun h r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      matrix, of_apply, term, Pi.zero_apply] at e
    simp only [map_sum, map_mul, hc, mul_assoc, ← Finset.mul_sum, e, mul_zero, map_zero]
  · have nz := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (K := Frac Γ) b.property
    apply mul_ne_zero nz hi
    rw [← hc, z, map_zero]

theorem relation (u : R → I → Γ) (low : (matrix u).rank < Fintype.card I) :
    ∃ (c : I → Pol Γ) (a : I → Γ), Law c ∧
      ∀ r, Solves c (fun j => u r j + a j) := by
  obtain ⟨_,h,nz⟩ := polynomial_relation u low
  exact standardize h nz

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
