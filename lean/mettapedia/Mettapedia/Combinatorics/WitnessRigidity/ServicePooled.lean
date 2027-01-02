import Mettapedia.Combinatorics.WitnessRigidity.ServiceRepetition

/-!
# Power bounds for service with a single shared capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset
open scoped Classical BigOperators

noncomputable section

variable {X : Type*} [Fintype X] {u f : X → ℚ} {K : ℚ}

def pooled (u : X → ℚ) (K : ℚ) (n : ℕ) :=
  ∑ x : Fin n → X, min (∏ i, u (x i)) (K^n)

theorem load_power (u : X → ℚ) (n : ℕ) :
    ∑ x : Fin n → X, ∏ i, u (x i) = (∑ z, u z)^n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) z => u z)]
  simp

theorem pooled_bounds (hu : ∀ z, 0 ≤ u z) (hk : 0 ≤ K) (n : ℕ) :
    0 ≤ pooled u K n ∧ pooled u K n ≤ (∑ z, u z)^n := by
  refine ⟨sum_nonneg fun _ _ => le_min (prod_nonneg fun _ _ => hu _) (pow_nonneg hk _),?_⟩
  rw [← load_power u]
  exact sum_le_sum fun _ _ => min_le_left _ _

theorem pooled_upper (hu : ∀ z, 0 ≤ u z) (hf : ∀ z, 0 ≤ f z) (hk : 0 ≤ K)
    (r : ℕ) (h : ∀ z, u z ^ r * K ≤ f z ^ (r+1)) (n : ℕ) :
    pooled u K n ≤ (∑ z, f z)^n := by
  rw [← load_power f]
  apply sum_le_sum
  intro x _
  let L := ∏ i, u (x i)
  have hl : 0 ≤ L := prod_nonneg fun _ _ => hu _
  have he : L^r * K^n ≤ (∏ i, f (x i))^(r+1) := by
    have hh := prod_le_prod₀ (s := (univ : Finset (Fin n)))
      (fun i _ => mul_nonneg (pow_nonneg (hu (x i)) r) hk) (fun i _ => h (x i))
    simpa [prod_mul_distrib,prod_pow,L] using hh
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero r) (prod_nonneg fun _ _ => hf _)
  rw [pow_succ]
  exact (mul_le_mul (pow_le_pow_left₀ (le_min hl (pow_nonneg hk _)) (min_le_left _ _) _)
    (min_le_right _ _) (le_min hl (pow_nonneg hk _)) (pow_nonneg hl _)).trans he

theorem pooled_lower (hu : ∀ z, 0 ≤ u z) (hf : ∀ z, 0 ≤ f z) (hk : 0 < K)
    {r : ℕ} (hr : r ≠ 0) (h : ∀ z, u z ^ (r+1) ≤ f z ^ r * K) (n : ℕ) :
    (∑ z, u z)^n - pooled u K n ≤ (∑ z, f z)^n := by
  rw [← load_power f,← load_power u,pooled,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  let L := ∏ i, u (x i)
  have hl : 0 ≤ L := prod_nonneg fun _ _ => hu _
  have hh : 0 ≤ ∏ i, f (x i) := prod_nonneg fun _ _ => hf _
  rcases le_total L (K^n) with e|e
  · rw [min_eq_left e,sub_self]
    exact hh
  refine le_trans (sub_le_self _ (le_min hl (pow_nonneg hk.le _))) ?_
  apply le_of_pow_le_pow_left₀ hr hh
  apply le_of_mul_le_mul_right _ (pow_pos hk n)
  refine (mul_le_mul_of_nonneg_left e (pow_nonneg hl r)).trans ?_
  rw [← pow_succ]
  have hb := prod_le_prod₀ (s := (univ : Finset (Fin n)))
    (fun i _ => pow_nonneg (hu (x i)) (r+1)) (fun i _ => h (x i))
  simpa [prod_mul_distrib,prod_pow,L] using hb

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
