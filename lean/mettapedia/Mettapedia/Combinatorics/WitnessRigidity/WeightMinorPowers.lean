import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorGeneric

/-!
# Power substitutions and distinct subset sums

The lower bound applies to every nonzero target parameter in any
field. For an indeterminate and a positive common weight, the selected
tests are also sufficient to recognize distinct subset sums.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

variable {k : ℕ} {K : Type*} [Field K]

def powers (t : K) (w : Var k → ℕ) (u : Var k) : K := t ^ w u

def total (w : Var k → ℕ) (S : Finset (Fin k)) := ∑ i ∈ S, w (some i)

theorem power_product (t : K) (w : Var k → ℕ) (S : Finset (Fin k)) :
    product (powers t w) S = t ^ total w S := by
  simp only [product, powers, total, prod_pow_eq_pow_sum]

theorem sum_injective {t : K} {w : Var k → ℕ} (h : Faithful (powers t w)) :
    Function.Injective (total w) := by
  intro S T eq
  apply h
  rw [power_product, power_product, eq]

theorem power_faithful {t : K} {w : Var k → ℕ}
    (ht : Function.Injective (fun n : ℕ => t ^ n)) (inj : Function.Injective (total w)) :
    Faithful (powers t w) := by
  intro S T eq
  rw [power_product, power_product] at eq
  exact inj (ht eq)

theorem necessary {w : Var k → ℕ} {t : K} (size : 2 ≤ k) (even : Even k) (nz : t ≠ 0)
    (keep : Keeps (generic k) (powers t w)) : Function.Injective (total w) :=
  sum_injective (generic_keeps size even (fun _ => pow_ne_zero _ nz) keep)

theorem counting {w : Var k → ℕ} (inj : Function.Injective (total w)) :
    2^k ≤ total w univ + 1 := by
  have sub : (univ : Finset (Finset (Fin k))).image (total w) ⊆ range (total w univ + 1) := by
    intro x hx
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (sum_le_sum_of_subset (subset_univ S))
  have h := card_le_card sub
  rw [card_range, card_image_of_injective _ inj, card_univ, Fintype.card_finset,
    Fintype.card_fin] at h
  exact h

theorem lower {w : Var k → ℕ} {t : K} {B : ℕ}
    (size : 2 ≤ k) (even : Even k) (nz : t ≠ 0)
    (keep : Keeps (generic k) (powers t w)) (bound : ∀ i, w (some i) ≤ B) :
    2^k ≤ k * B + 1 := by
  apply (counting (necessary size even nz keep)).trans
  apply Nat.add_le_add_right
  unfold total
  simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => bound i)

/-- A univariate function field, written with the singleton variable set. -/
noncomputable def parameter : Source 0 := generic 0 none

theorem parameter_ne : parameter ≠ 0 := generic_nonzero 0 none

theorem parameter_injective : Function.Injective (fun n : ℕ => parameter ^ n) := by
  intro a b eq
  change parameter ^ a = parameter ^ b at eq
  unfold parameter generic at eq
  rw [← map_pow, ← map_pow] at eq
  have e := IsFractionRing.injective (Poly 0) (Source 0) eq
  have h := congrArg (MvPolynomial.eval fun _ => (2 : ℚ)) e
  simp only [map_pow, MvPolynomial.eval_X] at h
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective h

theorem parameter_regular {w : Var k → ℕ} (size : 2 ≤ k) (pos : 0 < w none) :
    Regular (powers parameter w) := by
  have ne : powers parameter w none ≠ 1 :=
    (parameter_injective.ne pos.ne').trans_eq (pow_zero parameter)
  refine ⟨ne, ?_⟩
  rw [dense_det ne (by omega)]
  apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ne))
  intro e
  let m := algebraMap (Poly 0) (Source 0)
  have h : m (MvPolynomial.X none ^ w none + (k : Poly 0) - 1) = m 0 := by
    rw [map_sub, map_add, map_natCast, map_one, map_zero, map_pow]
    exact e
  have pol := IsFractionRing.injective (Poly 0) (Source 0) h
  have bad := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) pol
  simp at bad
  omega

theorem parameter_iff {w : Var k → ℕ} (size : 2 ≤ k) (even : Even k) (pos : 0 < w none) :
    Tests (powers parameter w) ↔ Function.Injective (total w) := by
  rw [tests_iff size even (parameter_regular size pos) (fun _ => pow_ne_zero _ parameter_ne)]
  exact ⟨sum_injective, power_faithful parameter_injective⟩

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
