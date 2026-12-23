import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products of distances along a circle rotation

An exponential lower bound on each return distance already implies
an exponential lower bound on the product of the first N distances.
A direct product of the individual bounds would lose a factor of N
in the exponent. The proof takes the closest return as a block length
and uses a determinant to separate all the points of the last block.
-/

noncomputable section
set_option autoImplicit false

open Finset Real

namespace Mettapedia.Analysis.RotationProduct

private lemma separated (s : Finset ℕ) {x : ℕ → ℝ} {a d : ℝ} (ha : 0 ≤ a)
    (hd : 0 < d) (hx : ∀ i ∈ s, a ≤ x i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |x i - x j|) :
    ∏ k ∈ range #s, (a + k*d) ≤ ∏ i ∈ s, x i := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image x h
    have hh : ∀ j ∈ s.erase i, a + d ≤ x j := by
      intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      have hb := hsep j hj i hi hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin j hj))] at hb
      exact add_le_of_le_sub_left (le_trans hb (sub_le_sub_left (hx i hi) _))
    have hc : #s = #(s.erase i) + 1 := by
      have := card_pos.mpr h
      rw [card_erase_of_mem hi]
      omega
    rw [hc, prod_range_succ', ← prod_erase_mul _ _ hi, Nat.cast_zero, zero_mul, add_zero]
    refine mul_le_mul ?_ (hx _ hi) ha (prod_nonneg fun j hj => ha.trans (hx _ (mem_of_mem_erase hj)))
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    refine le_trans (le_of_eq ?_) (ih _ (erase_ssubset hi) (add_nonneg ha hd.le) hh
      (fun j hj k hk => hsep _ (mem_of_mem_erase hj) _ (mem_of_mem_erase hk)))
    apply prod_congr rfl
    intro k _
    ring

private lemma half_bound (s : Finset ℕ) {x : ℕ → ℝ} {a Q : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hQ : 0 < Q) (hx : ∀ i ∈ s, a ≤ x i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Q ≤ |x i - x j|) :
    a * exp (-Q) ≤ ∏ i ∈ s, x i := by
  refine le_trans ?_ (separated s ha (by positivity) hx hsep)
  generalize #s = m
  cases m with
  | zero =>
    simp only [range_zero, prod_empty]
    exact mul_le_one₀ ha' (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hQ.le))
  | succ m =>
    rw [prod_range_succ', Nat.cast_zero, zero_mul, add_zero, mul_comm a]
    refine mul_le_mul_of_nonneg_right ?_ ha
    have hb := pow_div_factorial_le_exp Q hQ.le m
    rw [div_le_iff₀ (by positivity), mul_comm] at hb
    calc
      exp (-Q) ≤ (m.factorial : ℝ) / Q^m := by
        rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), div_mul_eq_mul_div,
          one_le_div (by positivity)]
        exact hb
      _ = ∏ k ∈ range m, (((k : ℝ) + 1) * (1/Q)) := by
        rw [prod_mul_distrib, prod_const, card_range, one_div, inv_pow, ← div_eq_mul_inv]
        congr 1
        exact_mod_cast Nat.factorial_eq_prod_range_add_one m
      _ ≤ _ := prod_le_prod (fun k _ => by positivity) (fun k _ => by
        rw [Nat.cast_add, Nat.cast_one]
        exact le_add_of_nonneg_left ha)

/-- Signed error in the nearest integer to the n-th multiple of α. -/
def residual (α : ℝ) (n : ℕ) : ℝ := n * α - round (n * α)

variable {α C : ℝ} {q j : ℕ}

private lemma determinant (hj : 0 < j) (hlt : j < q)
    (hp : 0 < |residual α q|) (h : |residual α q| ≤ |residual α j|) :
    1 / (2 * q : ℝ) ≤ |residual α j| := by
  let m := (j : ℤ) * round (q * α) - (q : ℤ) * round (j * α)
  have he : (m : ℝ) = q * residual α j - j * residual α q := by
    unfold m residual
    push_cast
    ring
  have hm : 1 ≤ |(m : ℝ)| := by
    suffices m ≠ 0 by exact_mod_cast Int.one_le_abs this
    intro hz
    rw [hz, Int.cast_zero] at he
    have hh := congrArg (fun t : ℝ => |t|) (sub_eq_zero.mp he.symm)
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at hh
    have hlt' : (j : ℝ) < q := by exact_mod_cast hlt
    exact (mul_lt_mul_of_pos_right hlt' hp).not_ge
      ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)).trans_eq hh)
  have hq : 0 < q := hj.trans hlt
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := hm
    _ ≤ (q : ℝ) * |residual α j| + j * |residual α q| := by
      rw [he]
      simpa only [abs_mul, Nat.abs_cast] using abs_sub (q * residual α j) (j * residual α q)
    _ ≤ q * |residual α j| + q * |residual α j| := by
      exact add_le_add_right (mul_le_mul (by exact_mod_cast hlt.le) h (abs_nonneg _)
        (Nat.cast_nonneg q)) _
    _ = _ := by ring

private lemma apart (i j : ℕ) (h : j < i) (hq : i-j < q)
    (hp : 0 < |residual α q|) (hm : |residual α q| ≤ |residual α (i-j)|) :
    1 / (2 * q : ℝ) ≤ |residual α i - residual α j| := by
  refine (determinant (Nat.sub_pos_of_lt h) hq hp hm).trans ?_
  unfold residual
  refine le_trans (round_le _ (round (i*α) - round (j*α))) (le_of_eq ?_)
  rw [Nat.cast_sub h.le, Int.cast_sub]
  congr 1
  ring

private lemma block_bound {s : Finset ℕ} (x : ℕ → ℝ)
    (hC : 0 ≤ C) (hq : 0 < q)
    (hmin : ∀ i ∈ s, exp (-C*q) ≤ |x i|)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/(2*q : ℝ) ≤ |x i - x j|) :
    exp (-(2*C+4)*q) ≤ ∏ i ∈ s, |x i| := by
  have ha := (exp_pos (-C*q)).le
  have ha' := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hC) (Nat.cast_nonneg q))
  have hQ : 0 < (2*q : ℝ) := by positivity
  rw [← prod_filter_mul_prod_filter_not s (fun i => 0 ≤ x i)]
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (half_bound _ (x := fun i => |x i|) ha ha' hQ
      (fun i hi => hmin _ (mem_filter.mp hi).1) ?_)
    (half_bound _ (x := fun i => |x i|) ha ha' hQ
      (fun i hi => hmin _ (mem_filter.mp hi).1) ?_)
    (by positivity) (prod_nonneg fun _ _ => abs_nonneg _))
  · simp only [← exp_add]
    congr 1
    ring
  · intro i hi j hj h
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    rw [abs_of_nonneg hi', abs_of_nonneg hj']
    exact hsep _ hi _ hj h
  · intro i hi j hj h
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    rw [abs_of_neg (not_le.mp hi'), abs_of_neg (not_le.mp hj'), neg_sub_neg,
      abs_sub_comm]
    exact hsep _ hi _ hj h

/-- Return distances with exponential lower bounds have products with
exponential lower bounds. The single-return assumption is needed only
through the given horizon. -/
theorem product (hC : 0 ≤ C) (N : ℕ)
    (h : ∀ j : ℕ, 0 < j → j ≤ N → exp (-C*j) ≤ |residual α j|) :
    exp (-(2*C+4)*N) ≤ ∏ i ∈ Ico 1 (N+1), |residual α i| := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · simp [hN]
    have hn : (Ico 1 (N+1)).Nonempty := ⟨N, by simp; omega⟩
    obtain ⟨q, hq, hm⟩ := exists_min_image _ (fun j => |residual α j|) hn
    obtain ⟨hq, hqN⟩ := mem_Ico.mp hq
    have H := h q hq (by omega)
    have hne := (exp_pos _).trans_le H
    have hl := ih (N-q) (by omega) (fun j hj hj' => h j hj (by omega))
    have hr : exp (-(2*C+4)*q) ≤ ∏ i ∈ Ico (N-q+1) (N+1), |residual α i| := by
      apply block_bound _ hC hq
      · intro i hi
        rw [mem_Ico] at hi
        exact H.trans (hm i (mem_Ico.mpr (by omega)))
      · intro i hi j hj hij
        rw [mem_Ico] at hi hj
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · rw [abs_sub_comm]
          exact apart j i hlt (by omega) hne (hm _ (mem_Ico.mpr (by omega)))
        · exact apart i j hlt (by omega) hne (hm _ (mem_Ico.mpr (by omega)))
    rw [← prod_Ico_consecutive _ (show 1 ≤ N-q+1 by omega) (show N-q+1 ≤ N+1 by omega)]
    refine le_trans (le_of_eq ?_) (mul_le_mul hl hr (exp_pos _).le
      (prod_nonneg fun _ _ => abs_nonneg _))
    rw [← exp_add, ← mul_add, Nat.cast_sub (show q ≤ N by omega), sub_add_cancel]

private lemma log_gap_aux {x y : ℕ} (hx : 0 < x) (h : x < y) :
    1 ≤ y * |log (x : ℝ) - log (y : ℝ)| := by
  have hy : 0 < (y : ℝ) := by exact_mod_cast hx.trans h
  have ht := log_le_sub_one_of_pos (div_pos (show 0 < (x : ℝ) by positivity) hy)
  rw [log_div (by positivity) hy.ne'] at ht
  have hl := (le_div_iff₀ hy).mp (add_le_of_le_sub_right ht)
  have hh : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (log (x : ℝ) - log (y : ℝ))) hy.le]

private lemma log_gap {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≠ y) {b : ℝ} (hxb : (x : ℝ) ≤ b) (hyb : (y : ℝ) ≤ b) :
    1 ≤ b * |log (x : ℝ) - log (y : ℝ)| := by
  rcases lt_or_gt_of_ne h with h|h
  · exact (log_gap_aux hx h).trans (mul_le_mul_of_nonneg_right hyb (abs_nonneg _))
  · rw [abs_sub_comm]
    exact (log_gap_aux hy h).trans (mul_le_mul_of_nonneg_right hxb (abs_nonneg _))

private lemma nearest_in_range (h : 0 ≤ α) (h' : α ≤ 1) (j : ℕ) :
    ∃ k : ℕ, round (j * α) = (k : ℤ) ∧ k ≤ j := by
  have ha : (-1 : ℤ) < round (j * α) := by
    have := sub_half_lt_round (j*α)
    have h₀ : (-1 : ℝ) < round (j * α) := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h]
    exact_mod_cast h₀
  have hb : round (j * α) < (j : ℤ) + 1 := by
    have := round_le_add_half (j*α)
    have h₁ : (round (j * α) : ℝ) < j+1 := by
      linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) j)]
    exact_mod_cast h₁
  exact ⟨(round (j*α)).toNat, by omega, by omega⟩

/-- Two coprime group sizes give the required separation by the gap
between distinct integer powers. -/
theorem ratio {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) (hc : a.Coprime b) (N : ℕ) :
    exp (-(4 * log b + 4)*N) ≤
      ∏ i ∈ Ico 1 (N+1), |residual (log a / log b) i| := by
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb := ha'.trans_le hab'
  have hl := log_pos hb
  rw [show 4 * log b + 4 = 2 * (2 * log b) + 4 by ring]
  refine product (by positivity) N ?_
  intro j hj _
  obtain ⟨k, hk, hkj⟩ := nearest_in_range (div_nonneg (log_pos ha').le hl.le)
    ((div_le_one hl).mpr (log_le_log (by linarith) hab')) j
  have hne : a^j ≠ b^k := by
    intro he
    exact (Nat.one_lt_pow hj.ne' ha).ne ((hc.pow j k).eq_one_of_dvd (dvd_of_eq he)).symm
  have hu : 0 < b := by omega
  have hh := log_gap (x := a^j) (y := b^k) (pow_pos (by omega) _)
    (by positivity) hne (b := (b : ℝ)^j)
    (by exact_mod_cast Nat.pow_le_pow_left hab j)
    (by exact_mod_cast Nat.pow_le_pow_right hu hkj)
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow] at hh
  have hr : j * log a - k * log b = residual (log a / log b) j * log b := by
    rw [residual, hk, Int.cast_natCast, sub_mul, mul_assoc, div_mul_cancel₀ _ hl.ne']
  rw [hr, abs_mul, abs_of_pos hl, mul_comm |residual _ _|, ← mul_assoc] at hh
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine hh.trans ?_
  rw [show 2 * log b * j = j * log b + j * log b by ring, exp_add,
    exp_nat_mul, exp_log (by linarith)]
  have he : log b ≤ (b : ℝ)^j := by
    exact (log_le_self (by linarith)).trans (le_self_pow₀ hb.le hj.ne')
  rw [mul_comm |residual _ _|]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (abs_nonneg _)

end Mettapedia.Analysis.RotationProduct
