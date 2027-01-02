import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-!
# A positive expansion of an exponential pairing

A word of coordinate indices and one sign describe a term of rank
one. Both factors lie in [1/2, 3/2] on the unit cube. The lengths
have factorial tails, and grouping the expansion into a probability
mixture does not require either endpoint to be nonzero.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.Analysis.PositiveExponential
open Finset

abbrev Tag (I : Type*) := Σ n : ℕ, (Fin n → I) × Bool

variable {I : Type*}

def feature (x : I → ℝ) (a : Tag I) : ℝ :=
  if a.1 = 0 then 1
  else 1 + (if a.2.2 then 1 else -1) * (∏ i, x (a.2.1 i)) / 2

theorem feature_bounds {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (a : Tag I) :
    1/2 ≤ feature x a ∧ feature x a ≤ 3/2 := by
  have hh : |∏ i, x (a.2.1 i)| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hx _)
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  unfold feature
  split_ifs <;> constructor <;> linarith

variable [Fintype I]

def price (u : ℝ) (a : Tag I) : ℝ :=
  if a.1 = 0 then (1 - 4 * (Real.exp (u * Fintype.card I) - 1)) / 2
  else 2 * u^a.1 / a.1.factorial

def term (u : ℝ) (x y : I → ℝ) (a : Tag I) :=
  price u a * feature x a * feature y a

variable {u : ℝ}

theorem price_nonneg (hu : 0 ≤ u) (hs : u * Fintype.card I ≤ 1/10) (a : Tag I) :
    0 ≤ price u a := by
  unfold price
  split
  · have hb := Real.exp_bound_div_one_sub_of_interval
      (show 0 ≤ u * Fintype.card I by positivity) (by linarith)
    have hh : 1 / (1 - u * Fintype.card I) ≤ 10/9 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - u * Fintype.card I)]
      linarith
    linarith
  · positivity

theorem term_bounds (hu : 0 ≤ u) (hs : u * Fintype.card I ≤ 1/10)
    {x y : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (a : Tag I) :
    price u a / 4 ≤ term u x y a ∧ term u x y a ≤ 9 * price u a / 4 := by
  have hp := price_nonneg hu hs a
  obtain ⟨ha,hb⟩ := feature_bounds hx a
  obtain ⟨hc,hd⟩ := feature_bounds hy a
  have h₁ := mul_le_mul ha hc (by norm_num) (by linarith)
  have h₂ := mul_le_mul hb hd (by linarith) (by norm_num)
  unfold term
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_left h₂ hp]

theorem layer (u : ℝ) (x y : I → ℝ) (n : ℕ) :
    ∑ a : (Fin (n+1) → I) × Bool, term u x y ⟨n+1, a⟩ =
      4 * ((u * Fintype.card I)^(n+1) / (n+1).factorial) +
      (u * ∑ i, x i * y i)^(n+1) / (n+1).factorial := by
  classical
  rw [Fintype.sum_prod_type]
  let c := u^(n+1) / (n+1).factorial
  have h (w : Fin (n+1) → I) :
      ∑ b : Bool, term u x y ⟨n+1, (w,b)⟩ =
        4*c + c * ∏ i, (x (w i) * y (w i)) := by
    rw [Fintype.sum_bool, prod_mul_distrib]
    simp [term, price, feature, c]
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_const, ← mul_sum, ← Fintype.prod_sum
    (fun (_ : Fin (n+1)) (i : I) ↦ x i * y i)]
  simp [c, mul_pow]
  ring

private theorem exp_tail (z : ℝ) :
    HasSum (fun n : ℕ ↦ z^(n+1) / (n+1).factorial) (Real.exp z - 1) := by
  simpa [Real.exp_eq_exp_ℝ] using
    (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp z)

/-- The separated factors sum absolutely to the full exponential pairing. -/
theorem expansion (hu : 0 ≤ u) (hs : u * Fintype.card I ≤ 1/10)
    {x y : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    HasSum (term u x y) (Real.exp (u * ∑ i, x i * y i)) := by
  classical
  have hn (a : Tag I) : 0 ≤ term u x y a :=
    le_trans (div_nonneg (price_nonneg hu hs a) (by norm_num)) (term_bounds hu hs hx hy a).1
  have he : HasSum (fun n : ℕ ↦ ∑' a : (Fin n → I) × Bool, term u x y ⟨n,a⟩)
      (Real.exp (u * ∑ i, x i * y i)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have hh := ((exp_tail (u * Fintype.card I)).mul_left 4).add (exp_tail (u * ∑ i, x i * y i))
    simp_rw [tsum_fintype, layer]
    convert hh using 1 <;> try rfl
    simp [Fintype.sum_prod_type, term, feature, price]
    ring
  have ht := (summable_sigma_of_nonneg hn).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, he.summable⟩
  exact ht.hasSum_iff.mpr (ht.tsum_sigma.trans he.tsum_eq)

private theorem at_zero (u : ℝ) :
    term u (fun _ : I ↦ 0) (fun _ ↦ 0) = price u := by
  have hz (a : Tag I) : feature (fun _ ↦ 0) a = 1 := by
    rcases a with ⟨n,a⟩
    cases n <;> simp [feature]
  funext a
  simp [term, hz]

theorem normalized (hu : 0 ≤ u) (hs : u * Fintype.card I ≤ 1/10) :
    HasSum (price (I := I) u) 1 := by
  simpa [at_zero] using expansion hu hs (x := fun _ ↦ 0) (y := fun _ ↦ 0)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Total price at each strictly positive length. -/
theorem length_price (I : Type*) [Fintype I] (u : ℝ) (n : ℕ) :
    ∑ a : (Fin (n+1) → I) × Bool, price u ⟨n+1,a⟩ =
      4 * ((u * Fintype.card I)^(n+1) / (n+1).factorial) := by
  simpa [at_zero] using layer u (fun _ : I ↦ 0) (fun _ ↦ 0) n

end Mettapedia.Analysis.PositiveExponential
