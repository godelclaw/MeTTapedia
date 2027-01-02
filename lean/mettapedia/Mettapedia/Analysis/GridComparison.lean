import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Comparing finite expansions at a changing grid

Suppose a coefficient of a polynomial in a scale variable is itself a
polynomial in an offset. At adjacent offsets the two scale expansions
agree to within an error at enough separated test points. These points
may move each time the offset changes. A second interpolation recovers a
uniform bound on the variation of the coefficient on a whole disk.

The node locations in either interpolation need no upper bound on their
successive gaps. Both losses depend explicitly on the separation.
-/

noncomputable section
set_option autoImplicit false

open Finset Polynomial
namespace Mettapedia.Analysis.GridComparison

variable {𝕜 : Type*} [NormedField 𝕜]
variable {m n : ℕ} {R δ ε : ℝ} {x : ℕ → 𝕜}

/-- A grid of n + 1 points in a closed ball, with pairwise separation δ. -/
structure Grid (x : ℕ → 𝕜) (n : ℕ) (R δ : ℝ) : Prop where
  pos : 0 < δ
  radius : ∀ i ≤ n, ‖x i‖ ≤ R
  gap : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → δ ≤ ‖x i - x j‖

theorem Grid.nonneg (g : Grid x n R δ) : 0 ≤ R :=
  (norm_nonneg _).trans (g.radius 0 (Nat.zero_le _))

theorem Grid.injective (g : Grid x n R δ) :
    Set.InjOn x (↑(range (n+1)) : Set ℕ) := by
  intro i hi j hj he
  by_contra h
  have hh := g.gap i (Nat.le_of_lt_succ (mem_range.mp hi)) j
    (Nat.le_of_lt_succ (mem_range.mp hj)) h
  rw [he, sub_self, norm_zero] at hh
  exact g.pos.not_ge hh

private lemma product_coeff (s : Finset ℕ) (hR : 0 ≤ R)
    (hx : ∀ j ∈ s, ‖x j‖ ≤ R) (k : ℕ) :
    ‖(∏ j ∈ s, (X - C (x j))).coeff k‖ ≤ (1+R) ^ #s := by
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert j s hj ih =>
    have h := ih (fun i hi => hx i (mem_insert_of_mem hi))
    have hj' := hx j (mem_insert_self _ _)
    let p : 𝕜[X] := ∏ i ∈ s, (X - C (x i))
    rw [prod_insert hj, card_insert_of_notMem hj, sub_mul, coeff_sub, coeff_C_mul]
    have hX : ‖(X * p).coeff k‖ ≤ (1 + R) ^ #s := by
      cases k with
      | zero => simp; positivity
      | succ k => rw [coeff_X_mul]; exact h k
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, pow_succ', add_mul, one_mul]
    exact add_le_add hX (mul_le_mul hj' (h k) (norm_nonneg _) hR)

private theorem Grid.denominator (g : Grid x n R δ) {i : ℕ} (hi : i ≤ n) :
    ‖∏ j ∈ (range (n+1)).erase i, (x i - x j)⁻¹‖ ≤ δ⁻¹ ^ n := by
  have hc : #((range (n+1)).erase i) = n := by
    rw [card_erase_of_mem (by simp [hi]), card_range, Nat.add_sub_cancel]
  rw [norm_prod]
  refine le_trans (prod_le_prod₀ (g := fun _ => δ⁻¹) (fun _ _ => norm_nonneg _)
    (fun j hj => ?_)) (by rw [prod_const, hc])
  have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj))
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le g.pos (g.gap i hi j hj' (Ne.symm (mem_erase.mp hj).1))

private theorem Grid.basis_coeff (g : Grid x n R δ) {i : ℕ} (hi : i ≤ n) (k : ℕ) :
    ‖(Lagrange.basis (range (n+1)) x i).coeff k‖ ≤ ((1+R)/δ)^n := by
  have hc : #((range (n+1)).erase i) = n := by
    rw [card_erase_of_mem (by simp [hi]), card_range, Nat.add_sub_cancel]
  simp only [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, ← map_prod,
    coeff_C_mul, norm_mul]
  have hp := product_coeff ((range (n+1)).erase i) g.nonneg
    (fun j hj => g.radius j (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj)))) k
  rw [hc] at hp
  rw [div_eq_inv_mul, mul_pow]
  exact mul_le_mul (g.denominator hi) hp (norm_nonneg _) (by have := g.pos; positivity)

/-- Loss for recovering one coefficient of any order. -/
def loss (n : ℕ) (R δ : ℝ) : ℝ := ((n+1 : ℕ) : ℝ) * ((1+R)/δ)^n

theorem Grid.loss_nonneg (g : Grid x n R δ) : 0 ≤ loss n R δ := by
  have := g.pos
  have := g.nonneg
  unfold loss
  positivity

theorem Grid.coeff (g : Grid x n R δ) {p : 𝕜[X]} (hp : p.natDegree ≤ n)
    (h : ∀ i ≤ n, ‖p.eval (x i)‖ ≤ ε) (j : ℕ) :
    ‖p.coeff j‖ ≤ loss n R δ * ε := by
  have hd : p.degree < ↑(#(range (n+1))) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  conv_lhs => rw [Lagrange.eq_interpolate g.injective hd,
    Lagrange.interpolate_apply, finsetSum_coeff]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => ((1+R)/δ)^n * ε)
    (fun i hi => ?_)) (by rw [sum_const, nsmul_eq_mul, card_range, loss, mul_assoc])
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_C_mul, norm_mul, mul_comm]
  exact mul_le_mul (g.basis_coeff hi' j) (h i hi') (norm_nonneg _)
    (by have := g.nonneg; have := g.pos; positivity)

/-- Evaluation on an entire ball, including off the line of real samples
when the field is complex. -/
theorem Grid.value (g : Grid x n R δ) {p : 𝕜[X]} (hp : p.natDegree ≤ n)
    (he : 0 ≤ ε) (h : ∀ i ≤ n, ‖p.eval (x i)‖ ≤ ε)
    {z : 𝕜} {T : ℝ} (hz : ‖z‖ ≤ T) :
    ‖p.eval z‖ ≤ ((n+1 : ℕ) : ℝ) * ((T+R)/δ)^n * ε := by
  have hd : p.degree < ↑(#(range (n+1))) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  conv_lhs => rw [Lagrange.eq_interpolate g.injective hd,
    Lagrange.interpolate_apply, eval_finsetSum]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => ε * ((T+R)/δ)^n)
    (fun i hi => ?_)) (by rw [sum_const, nsmul_eq_mul, card_range, mul_comm ε, mul_assoc])
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc : #((range (n+1)).erase i) = n := by
    rw [card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
  rw [eval_mul, eval_C, norm_mul]
  refine mul_le_mul (h i hi') ?_ (norm_nonneg _) he
  simp only [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, ← map_prod, eval_mul,
    eval_C, eval_prod, eval_sub, eval_X, norm_mul]
  rw [norm_prod _ (fun j => z - x j), div_eq_inv_mul, mul_pow]
  refine mul_le_mul (g.denominator hi') ?_ (by positivity) (by have := g.pos; positivity)
  refine le_trans (prod_le_prod₀ (g := fun _ => T+R) (fun _ _ => norm_nonneg _)
    (fun j hj => ?_)) (by rw [prod_const, hc])
  exact norm_sub_le_of_le hz (g.radius j (Nat.le_of_lt_succ
    (mem_range.mp (mem_of_mem_erase hj))))

/-- Two descriptions of the same observations, with independent errors. -/
theorem Grid.compare (g : Grid x n R δ) {p q : 𝕜[X]} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) {y : ℕ → 𝕜} {η : ℝ}
    (h : ∀ i ≤ n, ‖p.eval (x i) - y i‖ ≤ ε)
    (h' : ∀ i ≤ n, ‖q.eval (x i) - y i‖ ≤ η) (j : ℕ) :
    ‖p.coeff j - q.coeff j‖ ≤ loss n R δ * (ε+η) := by
  rw [← coeff_sub]
  apply g.coeff ((natDegree_sub_le ..).trans (max_le hp hq))
  intro i hi
  rw [eval_sub, ← sub_sub_sub_cancel_right _ _ (y i)]
  exact norm_sub_le_of_le (h i hi) (h' i hi)

/-- Approximate repetitions at successive offsets force approximate
constancy. At each step t one may choose a new grid of scale arguments
and a new list of actual observations y. The coefficient is read in
units W^j, allowing for the rescaling of the argument of A. -/
theorem offset {S ρ T : ℝ} {a : ℕ → 𝕜} (ga : Grid a m S ρ)
    (A : ℕ → 𝕜[X]) (hA : ∀ t ≤ m, (A t).natDegree ≤ n)
    {Q : 𝕜[X]} (hQ : Q.natDegree ≤ m) (W : 𝕜) (j : ℕ)
    (hread : ∀ t ≤ m, Q.eval (a t) = W^j * (A t).coeff j)
    (he : 0 ≤ ε) (hl : 0 ≤ loss n R δ)
    (h : ∀ t < m, ∃ x y : ℕ → 𝕜, Grid x n R δ ∧
      (∀ i ≤ n, ‖(A t).eval (x i) - y i‖ ≤ ε) ∧
      ∀ i ≤ n, ‖(A (t+1)).eval (x i) - y i‖ ≤ ε)
    {z : 𝕜} (hz : ‖z‖ ≤ T) :
    ‖Q.eval z - Q.eval (a 0)‖ ≤ ((m+1 : ℕ) : ℝ) * ((T+S)/ρ)^m *
      (m * (‖W‖^j * (loss n R δ * (ε+ε)))) := by
  rw [← eval_C (a := Q.eval (a 0)) (x := z), ← eval_sub]
  refine ga.value ((natDegree_sub_le ..).trans (max_le hQ (by simp))) (by positivity) ?_ hz
  intro t ht
  rw [eval_sub, eval_C, ← sum_range_sub (fun k => Q.eval (a k))]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => ‖W‖^j * (loss n R δ * (ε+ε)))
    (fun k hk => ?_)) ?_
  · have hk' := (mem_range.mp hk).trans_le ht
    obtain ⟨x, y, gx, h₁, h₂⟩ := h k hk'
    rw [hread _ hk', hread _ hk'.le, ← mul_sub, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (gx.compare (hA _ hk') (hA _ hk'.le) h₂ h₁ j)
      (by positivity)
  · rw [sum_const, nsmul_eq_mul, card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end Mettapedia.Analysis.GridComparison
