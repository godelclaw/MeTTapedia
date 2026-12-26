import Mettapedia.ProbabilityTheory.BoundaryContinuation

/-!
# Finite continuation windows for contracting sums over parents

Each exterior comparison prepends a digit to an address. Summing at a
fixed length turns this operation into a shift without paying a separate
multiplicity. A survival bound at the last length closes the estimate.
The exponential rate and the length may change between successive steps.
-/

set_option autoImplicit false
noncomputable section

open Finset Real
open scoped Classical

namespace Mettapedia.ProbabilityTheory.BoundaryContinuation

variable {D : Type*} [Fintype D]

abbrev Rows (D : Type*) := (n : ℕ) → (Fin n → D) → ℝ

def mass (Z : Rows D) (n : ℕ) := ∑ w, Z n w

def window (Z : Rows D) (H : ℕ) (r : ℝ) :=
  (range (H+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun n => exp (n*r) * mass Z n)

variable {Z Y : Rows D} {H N n : ℕ} {r t L M : ℝ}

theorem mass_shift (n : ℕ)
    (h : ∀ w, Y n w ≤ L * ∑ d, Z (n+1) (Fin.cons d w)) :
    mass Y n ≤ L * mass Z (n+1) := by
  let e : D × (Fin n → D) ≃ (Fin (n+1) → D) := Fin.consEquiv fun _ => D
  refine (sum_le_sum (s := univ) (fun w _ => h w)).trans ?_
  unfold mass
  rw [← mul_sum, ← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  exact le_rfl

theorem window_le (h : ∀ n ≤ H, exp (n*r) * mass Z n ≤ M) : window Z H r ≤ M :=
  sup'_le _ _ (fun n hn => h n (Nat.le_of_lt_succ (mem_range.mp hn)))

theorem le_window (Z : Rows D) (r : ℝ) (hn : n ≤ H) :
    exp (n*r) * mass Z n ≤ window Z H r :=
  le_sup' (fun k : ℕ => exp (k*r)*mass Z k) (mem_range.mpr (Nat.lt_succ_of_le hn))

theorem first_le (Z : Rows D) (H : ℕ) (r : ℝ) : mass Z 0 ≤ window Z H r := by
  simpa using le_window Z r (Nat.zero_le H)

theorem sparse {C ε : ℝ} (n : ℕ) (W : Finset (Fin n → D))
    (hε : 0 ≤ ε) (h : ∀ w, Z n w ≤ C)
    (he : ∀ w ∉ W, Z n w ≤ ε) :
    mass Z n ≤ W.card * C + (Fintype.card D : ℝ)^n * ε := by
  calc
    _ ≤ ∑ w : Fin n → D, ((if w ∈ W then C else 0)+ε) := by
      apply sum_le_sum
      intro w _
      by_cases hw : w ∈ W
      · simpa [hw] using (h w).trans (le_add_of_nonneg_right hε)
      · simpa [hw] using he w hw
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp

theorem uniform_window (hr : 0 ≤ r) (hM : 0 ≤ M) (h : ∀ i ≤ H, mass Z i ≤ M) :
    window Z H r ≤ exp (H*r) * M := by
  apply window_le
  intro i hi
  refine (mul_le_mul_of_nonneg_left (h i hi) (exp_pos _).le).trans ?_
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hr)) hM

/-- The extra input row at H+1 is paid by a survival estimate.
The new window may be shorter. -/
theorem move (h : ∀ i ≤ N, ∀ w, Y i w ≤ L * ∑ d, Z (i+1) (Fin.cons d w))
    (hN : N ≤ H) (hL : 0 ≤ L) (hl : L ≤ exp (r/8))
    (ht : ∀ i ≤ N, (i:ℝ)*(t-r) ≤ r/8)
    (hM : 0 ≤ M) (hin : window Z H r ≤ M)
    (hend : exp ((↑H+1)*r) * mass Z (H+1) ≤ M) :
    window Y N t ≤ exp (-(3*r/4)) * M := by
  apply window_le
  intro i hi
  have hc : exp ((↑i+1)*r) * mass Z (i+1) ≤ M := by
    rcases (hi.trans hN).eq_or_lt with rfl | hlt
    · exact hend
    simpa only [Nat.cast_succ] using
      (le_window Z r (Nat.succ_le_of_lt hlt)).trans hin
  let a := (i:ℝ)*t-(↑i+1)*r
  calc
    _ ≤ exp (i*t) * (L * mass Z (i+1)) :=
      mul_le_mul_of_nonneg_left (mass_shift _ (h i hi)) (exp_pos _).le
    _ = exp a * L * (exp ((↑i+1)*r) * mass Z (i+1)) := by
      rw [show (i:ℝ)*t = a+(↑i+1)*r by unfold a; ring,exp_add]
      ring
    _ ≤ exp a * L * M := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ exp a * exp (r/8) * M := by gcongr
    _ ≤ _ := by
      rw [← exp_add]
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (by unfold a; linarith only [ht i hi])) hM

/-- Available margin for the other terms, including the contribution
with a held interior. -/
lemma margin (hr : 0 ≤ r) (hr' : r ≤ 1) :
    exp (-(3*r/4)) + r/16 ≤ exp (-(r/2)) := by
  have hl : 1/4 ≤ exp (-(3*r/4)) := by linarith only [hr', add_one_le_exp (-(3*r/4))]
  rw [show -(r/2) = -(3*r/4) + r/4 by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right hl hr,
    mul_le_mul_of_nonneg_left (add_one_le_exp (r/4)) (exp_pos (-(3*r/4))).le]

theorem contract {total source : ℝ}
    (h : ∀ i ≤ N, ∀ w, Y i w ≤ L * ∑ d, Z (i+1) (Fin.cons d w))
    (hN : N ≤ H) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hL : 0 ≤ L) (hl : L ≤ exp (r/8)) (ht : ∀ i ≤ N, (i:ℝ)*(t-r) ≤ r/8)
    (hM : 0 ≤ M) (hin : window Z H r ≤ M)
    (hend : exp ((↑H+1)*r) * mass Z (H+1) ≤ M)
    (hrest : total ≤ window Y N t + r/16 * M + source) :
    total ≤ exp (-(r/2)) * M + source := by
  have he := mul_le_mul_of_nonneg_right (margin hr hr') hM
  rw [add_mul] at he
  exact hrest.trans (add_le_add_left ((add_le_add_left
    (move h hN hL hl ht hM hin hend) _).trans he) _)

/-- Upper bound on the last row from a per-word survival estimate.
The factor a includes the sum over labels at one incoming location. -/
theorem terminal {a p : ℝ} (n : ℕ)
    (h : ∀ w, Z n w ≤ a * p^n) :
    exp (n*r) * mass Z n ≤ a * (exp r * Fintype.card D * p)^n := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun w _ => h w))
    (exp_pos _).le).trans ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,exp_nat_mul,mul_pow,mul_pow]
  exact le_of_eq (by ring)

/-- If r = θ + 1/λ, a change in λ of at most 1/(8A) works throughout
a window of length at most A times the new λ. -/
theorem change_rate {l₁ l₂ θ A : ℝ} (ht : 0 ≤ θ)
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hd : A*(l₁-l₂) ≤ 1/8)
    (hN : (N:ℝ) ≤ A*l₂) (i : ℕ) (hi : i ≤ N) :
    (i:ℝ)*((θ+1/l₂)-(θ+1/l₁)) ≤ (θ+1/l₁)/8 := by
  have hh : (i:ℝ) ≤ A*l₂ := le_trans (by exact_mod_cast hi) hN
  rcases le_total l₁ l₂ with h | h
  · have hl := one_div_le_one_div_of_le h₁ h
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (add_le_add_right hl θ))).trans (by positivity)
  have hl := one_div_le_one_div_of_le h₂ h
  refine (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (add_le_add_right hl θ))).trans ?_
  have he : A*l₂*((θ+1/l₂)-(θ+1/l₁)) = A*(l₁-l₂)/l₁ := by field_simp; ring
  rw [he]
  refine (div_le_div_of_nonneg_right hd h₁.le).trans ?_
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left ht) (by norm_num)

end Mettapedia.ProbabilityTheory.BoundaryContinuation
