import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Stability from a contracting product of varying maps

One step on the exceptional part of an interaction can be expansive.
An estimate after a fixed number of uninterrupted steps gives a
one-step estimate in a varying size function. This works between
different spaces, for nonlinear maps, and with an arbitrary horizon.
The perturbation cost is a short geometric sum involving only the
window length and the one-step Lipschitz bound.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.WindowStability

variable {X : ℕ → Type*} [∀ i, SeminormedAddCommGroup (X i)]
    (P : ∀ i, X i → X (i+1))

/-- Norm after a given number of uninterrupted steps. -/
def terminal : ℕ → (i : ℕ) → X i → ℝ
  | 0, _, x => ‖x‖
  | h+1, i, x => terminal h (i+1) (P i x)

/-- Discounting in the direction of earlier times. For q below one,
later terms in the window receive larger weights. -/
def size (q : ℝ) : ℕ → (i : ℕ) → X i → ℝ
  | 0, _, _ => 0
  | h+1, i, x => ‖x‖ + size q h (i+1) (P i x) / q

/-- Cost of injecting an error into a window. -/
def loss (q C : ℝ) : ℕ → ℝ
  | 0 => 0
  | h+1 => 1 + loss q C h * C / q

variable {H n : ℕ} {q C : ℝ}

theorem loss_nonneg (hq : 0 < q) (hc : 0 ≤ C) (h : ℕ) : 0 ≤ loss q C h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
      rw [loss]
      positivity

theorem one_le_loss (hq : 0 < q) (hc : 0 ≤ C) (hH : 0 < H) : 1 ≤ loss q C H := by
  cases H with
  | zero => contradiction
  | succ h =>
      rw [loss]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (loss_nonneg hq hc h) hc) hq.le)

theorem size_nonneg (hq : 0 < q) (h i : ℕ) (x : X i) : 0 ≤ size P q h i x := by
  induction h generalizing i with
  | zero => exact le_rfl
  | succ h ih =>
      rw [size]
      exact add_nonneg (norm_nonneg _) (div_nonneg (ih _ _) hq.le)

theorem norm_le_size (hq : 0 < q) (hH : 0 < H) (i : ℕ) (x : X i) :
    ‖x‖ ≤ size P q H i x := by
  cases H with
  | zero => contradiction
  | succ h =>
      rw [size]
      exact le_add_of_nonneg_right (div_nonneg (size_nonneg P hq h _ _) hq.le)

theorem size_zero (hz : ∀ i, P i 0 = 0) (q : ℝ) (h i : ℕ) : size P q h i 0 = 0 := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [size, hz, ih, norm_zero, zero_div, add_zero]

theorem size_perturb (hq : 0 < q) (hc : 0 ≤ C)
    (hp : ∀ i (x y : X i), ‖P i x - P i y‖ ≤ C * ‖x-y‖)
    (h i : ℕ) (x y : X i) :
    size P q h i x ≤ size P q h i y + loss q C h * ‖x-y‖ := by
  induction h generalizing i with
  | zero => simp [size, loss]
  | succ h ih =>
      have h₁ := (ih (i+1) (P i x) (P i y)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hp i x y) (loss_nonneg hq hc h)) _)
      rw [size, size, loss]
      calc
        _ ≤ (‖x-y‖ + ‖y‖) + (size P q h (i+1) (P i y) +
              loss q C h * (C * ‖x-y‖)) / q :=
          add_le_add (norm_le_norm_sub_add x y) (div_le_div_of_nonneg_right h₁ hq.le)
        _ = _ := by ring

theorem size_le (hq : 0 < q) (hc : 0 ≤ C) (hz : ∀ i, P i 0 = 0)
    (hp : ∀ i (x y : X i), ‖P i x - P i y‖ ≤ C * ‖x-y‖)
    (h i : ℕ) (x : X i) : size P q h i x ≤ loss q C h * ‖x‖ := by
  simpa only [size_zero P hz, zero_add, sub_zero] using size_perturb P hq hc hp h i x 0

/-- Exact boundary terms in shifting the window. -/
theorem shift (q : ℝ) (h i : ℕ) (x : X i) :
    size P q h (i+1) (P i x) / q =
      size P q h i x - ‖x‖ + terminal P h i x / q ^ h := by
  induction h generalizing i with
  | zero => simp [size, terminal]
  | succ h ih =>
      rw [size, size, terminal, add_div, ih, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem pure_step (hq : 0 < q) (i : ℕ) (x : X i)
    (ht : terminal P H i x ≤ q ^ H * ‖x‖) :
    size P q H (i+1) (P i x) ≤ q * size P q H i x := by
  rw [mul_comm, ← div_le_iff₀ hq, shift P q]
  have h := (div_le_iff₀ (pow_pos hq H)).mpr (by rwa [mul_comm] at ht :
    terminal P H i x ≤ ‖x‖ * q ^ H)
  linarith

/-- A stable coordinate and a window-controlled coordinate. Here u and v
are the old and new stable sizes, x and y the actual exceptional terms.
Only the sum of the two error estimates is needed. -/
theorem perturbed_step (hq : 0 < q) (hc : 0 ≤ C)
    (hp : ∀ i (x y : X i), ‖P i x - P i y‖ ≤ C * ‖x-y‖)
    (i : ℕ) {u v d : ℝ} (x : X i) (y : X (i+1))
    (ht : terminal P H i x ≤ q ^ H * ‖x‖)
    (h : v + loss q C H * ‖y - P i x‖ ≤ q * u + d) :
    v + size P q H (i+1) y ≤ q * (u + size P q H i x) + d := by
  linarith only [h, pure_step P hq i x ht, size_perturb P hq hc hp H (i+1) y (P i x)]

variable {μ K R : ℝ} {a W : ℕ → ℝ} {x : ∀ i, X i}

/-- An explicit contraction on an invariant ball. The disturbance
is assessed in the original coordinates and can contain a quadratic
term. The exceptional part may have its own smaller allowance W.
No local estimate is required after leaving either bound. -/
theorem localized (hq : 0 < q) (hc : 0 ≤ C) (hH : 0 < H)
    (hz : ∀ i, P i 0 = 0)
    (hp : ∀ i (x y : X i), ‖P i x - P i y‖ ≤ C * ‖x-y‖)
    (hμ : 0 ≤ μ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hr : q + loss q C H * (μ + K * R) < 1)
    (ha : ∀ i ≤ n, 0 ≤ a i)
    (h₀ : a 0 + loss q C H * ‖x 0‖ ≤ R)
    (hW : loss q C H * ‖x 0‖ ≤ W 0)
    (hstep : ∀ i < n, (∀ j ≤ i, a j + ‖x j‖ ≤ R ∧ ‖x j‖ ≤ W j) →
      terminal P H i (x i) ≤ q ^ H * ‖x i‖ ∧
      a (i+1) + loss q C H * ‖x (i+1) - P i (x i)‖ ≤ q * a i +
        loss q C H * (μ * (a i + ‖x i‖) + K * (a i + ‖x i‖) ^ 2) ∧
      q * W i + loss q C H * ‖x (i+1) - P i (x i)‖ ≤ W (i+1)) :
    ∀ i ≤ n, a i + ‖x i‖ ≤ (q + loss q C H * (μ + K * R)) ^ i *
      (a 0 + loss q C H * ‖x 0‖) ∧ ‖x i‖ ≤ W i := by
  let r := q + loss q C H * (μ + K * R)
  let A := a 0 + loss q C H * ‖x 0‖
  have hl := loss_nonneg hq hc H
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hA : 0 ≤ A := add_nonneg (ha 0 (Nat.zero_le n)) (by positivity)
  have hh (i : ℕ) (hi : i ≤ n) : a i + size P q H i (x i) ≤ r ^ i * A ∧
      size P q H i (x i) ≤ W i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero =>
          rw [pow_zero, one_mul]
          have hu := size_le P hq hc hz hp H 0 (x 0)
          exact ⟨add_le_add_right hu _, hu.trans hW⟩
      | succ i =>
          have hprev (j : ℕ) (hj : j ≤ i) : a j + ‖x j‖ ≤ R :=
            calc
              _ ≤ a j + size P q H j (x j) := add_le_add_right (norm_le_size P hq hH j _) _
              _ ≤ r ^ j * A := (ih j (by omega) (by omega)).1
              _ ≤ A := mul_le_of_le_one_left hA (pow_le_one₀ hr₀ hr.le)
              _ ≤ R := h₀
          obtain ⟨ht, herr, hw⟩ := hstep i hi fun j hj =>
            ⟨hprev j hj, (norm_le_size P hq hH j _).trans (ih j (by omega) (by omega)).2⟩
          constructor
          case right =>
            have hs := pure_step P hq i _ ht
            have he := size_perturb P hq hc hp H (i+1) (x (i+1)) (P i (x i))
            have hu := mul_le_mul_of_nonneg_left (ih i (by omega) (by omega)).2 hq.le
            linarith only [hs, he, hu, hw]
          have ht' := perturbed_step P hq hc hp i (x i) (x (i+1)) ht herr
          have ha' := ha i (by omega)
          have he : μ * (a i + ‖x i‖) + K * (a i + ‖x i‖) ^ 2 ≤
              (μ + K * R) * (a i + size P q H i (x i)) := by
            refine le_trans (b := (μ + K * R) * (a i + ‖x i‖)) ?_
              (mul_le_mul_of_nonneg_left (add_le_add_right (norm_le_size P hq hH i _) _)
                (by positivity))
            rw [add_mul, sq, ← mul_assoc]
            exact add_le_add_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hprev i le_rfl) hK) (by positivity)) _
          calc
            _ ≤ r * (a i + size P q H i (x i)) := by
              unfold r
              linarith only [ht', mul_le_mul_of_nonneg_left he hl]
            _ ≤ r * (r ^ i * A) := mul_le_mul_of_nonneg_left (ih i (by omega) (by omega)).1 hr₀
            _ = _ := by rw [pow_succ', mul_assoc]
  exact fun i hi => ⟨(add_le_add_right (norm_le_size P hq hH i _) _).trans (hh i hi).1,
    (norm_le_size P hq hH i _).trans (hh i hi).2⟩

section Stopping

open scoped Classical

variable (active : ℕ → Prop)

/-- Stop before the first inadmissible step or the end of the given trajectory. -/
def stop (i : ℕ) (u : X i) : X (i+1) := if active i then P i u else 0

theorem stop_zero (hz : ∀ i, active i → P i 0 = 0) (i : ℕ) : stop P active i 0 = 0 := by
  unfold stop
  split
  · exact hz _ ‹_›
  · rfl

theorem stop_lip (hc : 0 ≤ C)
    (hp : ∀ i, active i → ∀ u v : X i, ‖P i u - P i v‖ ≤ C * ‖u-v‖)
    (i : ℕ) (u v : X i) : ‖stop P active i u - stop P active i v‖ ≤ C * ‖u-v‖ := by
  by_cases h : active i
  · simpa only [stop, ite_eq_left h] using hp i h u v
  · simp only [stop, ite_eq_right h, sub_zero, norm_zero]
    positivity

theorem terminal_zero (hz : ∀ i, P i 0 = 0) (h i : ℕ) : terminal P h i 0 = 0 := by
  induction h generalizing i with
  | zero => exact norm_zero
  | succ h ih => rw [terminal, hz, ih]

theorem stop_terminal (hz : ∀ i, active i → P i 0 = 0)
    (h i : ℕ) (u : X i) :
    terminal (stop P active) h i u = 0 ∨
    (∀ j, i ≤ j → j < i+h → active j) ∧
      terminal (stop P active) h i u = terminal P h i u := by
  induction h generalizing i with
  | zero => exact Or.inr ⟨fun j hj hj' => by omega, rfl⟩
  | succ h ih =>
      rw [terminal]
      by_cases hi : active i
      · rw [show stop P active i u = P i u from ite_eq_left hi]
        rcases ih (i+1) (P i u) with he | ⟨ha, he⟩
        · exact Or.inl he
        · refine Or.inr ⟨fun j hj hj' => ?_, he⟩
          rcases Nat.eq_or_lt_of_le hj with rfl | hh
          · exact hi
          exact ha j hh (by omega)
      · rw [show stop P active i u = 0 from ite_eq_right hi]
        exact Or.inl (terminal_zero _ (stop_zero P active hz) h _)

end Stopping

/-- Finite horizon version with errors in the original sizes. In an
incomplete window no gain is assumed. The product hypothesis is needed
only at the actual starting term of a complete admissible window.
Neither estimate uses a bound on the number of such windows. -/
theorem finite_horizon (hq : 0 < q) (hc : 0 ≤ C) (hH : 0 < H)
    (hμ : 0 ≤ μ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hr : q + loss q C H * (μ + K * R) < 1)
    (ha : ∀ i ≤ n, 0 ≤ a i) (h₀ : a 0 + loss q C H * ‖x 0‖ ≤ R)
    (hW : loss q C H * ‖x 0‖ ≤ W 0)
    (hstep : ∀ i < n, (∀ j ≤ i, a j + ‖x j‖ ≤ R ∧ ‖x j‖ ≤ W j) →
      P i 0 = 0 ∧ (∀ u v : X i, ‖P i u - P i v‖ ≤ C * ‖u-v‖) ∧
      max 0 (a (i+1) - q * a i) + ‖x (i+1) - P i (x i)‖ ≤
        μ * (a i + ‖x i‖) + K * (a i + ‖x i‖) ^ 2 ∧
      q * W i + loss q C H * ‖x (i+1) - P i (x i)‖ ≤ W (i+1))
    (hprod : ∀ i, i+H ≤ n → (∀ j < i+H, a j + ‖x j‖ ≤ R ∧ ‖x j‖ ≤ W j) →
      terminal P H i (x i) ≤ q ^ H * ‖x i‖) :
    ∀ i ≤ n, a i + ‖x i‖ ≤ (q + loss q C H * (μ + K * R)) ^ i *
      (a 0 + loss q C H * ‖x 0‖) ∧ ‖x i‖ ≤ W i := by
  let active (i : ℕ) := i < n ∧ ∀ j ≤ i, a j + ‖x j‖ ≤ R ∧ ‖x j‖ ≤ W j
  have hz (i) (hi : active i) := (hstep i hi.1 hi.2).1
  have hp (i) (hi : active i) := (hstep i hi.1 hi.2).2.1
  apply localized (stop P active) hq hc hH (stop_zero P active hz)
    (stop_lip P active hc hp) hμ hK hR hr ha h₀ hW
  intro i hi hi'
  constructor
  · rcases stop_terminal P active hz H i (x i) with h | ⟨hh, ht⟩
    · rw [h]; positivity
    · have hlast := hh (i+H-1) (by omega) (by omega)
      rw [ht]
      exact hprod i (by have := hlast.1; omega) fun j hj => hlast.2 j (by omega)
  · rw [show stop P active i (x i) = P i (x i) from ite_eq_left ⟨hi, hi'⟩]
    obtain ⟨h,hw⟩ := (hstep i hi hi').2.2
    refine ⟨?_, hw⟩
    have hl := one_le_loss hq hc hH
    have hmax := le_max_right (0 : ℝ) (a (i+1) - q * a i)
    have h₁ := mul_le_mul_of_nonneg_right hl (le_max_left (0 : ℝ) (a (i+1) - q * a i))
    linarith only [hmax, h₁, mul_le_mul_of_nonneg_left h (loss_nonneg hq hc H)]

/-- Summing the cost of a localized change. The two errors injected
into the exceptional term are small in different ways. Its feedback
from the regular part must fit the exceptional allowance W even if
W is much smaller than the joint radius R. -/
theorem localized_sum {δ : ℕ → ℝ} {M : ℝ} {V : Type*} [SeminormedAddCommGroup V]
    {z : ℕ → V} (hq : 1 / 4 ≤ q) (hc : 0 ≤ C) (hH : 0 < H)
    (hμ : 0 ≤ μ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hr : q + loss q C H * (2 * μ) < 1)
    (ha : ∀ i ≤ n, 0 ≤ a i) (h₀ : a 0 + loss q C H * ‖x 0‖ ≤ R)
    (hW : loss q C H * ‖x 0‖ ≤ W 0)
    (hsmall : ∀ i < n, 0 ≤ δ i ∧ δ i ≤ μ ∧ δ i * R ≤ μ * W i ∧ W i ≤ W (i+1))
    (hstep : ∀ i < n, (∀ j ≤ i, a j ≤ R ∧ ‖x j‖ ≤ W j) →
      P i 0 = 0 ∧ (∀ u v : X i, ‖P i u - P i v‖ ≤ C * ‖u-v‖) ∧
      a (i+1) ≤ a i / 4 + μ * ‖x i‖ ∧
      ‖x (i+1) - P i (x i)‖ ≤ μ * ‖x i‖ + δ i * a i)
    (hprod : ∀ i, i+H ≤ n → (∀ j < i+H, a j ≤ R ∧ ‖x j‖ ≤ W j) →
      terminal P H i (x i) ≤ ‖x i‖ / 4)
    (hqH : 1 / 4 ≤ q ^ H)
    (hcost : ∀ i ≤ n, a i ≤ R → ‖x i‖ ≤ W i → ‖z i‖ ≤ M * (a i + ‖x i‖)) :
    ‖∑ i ∈ Finset.range (n+1), z i‖ ≤
      M * (a 0 + loss q C H * ‖x 0‖) / (1 - (q + loss q C H * (2 * μ))) := by
  let r := q + loss q C H * (2 * μ)
  let A := a 0 + loss q C H * ‖x 0‖
  have hq' : 0 < q := by linarith
  have hl := loss_nonneg hq' hc H
  have hA : 0 ≤ A := add_nonneg (ha 0 (Nat.zero_le n)) (by positivity)
  have hr' : 0 ≤ r := by unfold r; positivity
  have hb : ∀ i ≤ n, a i + ‖x i‖ ≤ r ^ i * A ∧ ‖x i‖ ≤ W i := by
    have hh : q + loss q C H * (2 * μ + 0 * R) < 1 := by simpa
    have hs (i : ℕ) (hi : i < n) (h : ∀ j ≤ i, a j + ‖x j‖ ≤ R ∧ ‖x j‖ ≤ W j) :
        P i 0 = 0 ∧ (∀ u v : X i, ‖P i u - P i v‖ ≤ C * ‖u-v‖) ∧
        max 0 (a (i+1) - q * a i) + ‖x (i+1) - P i (x i)‖ ≤
          2 * μ * (a i + ‖x i‖) + 0 * (a i + ‖x i‖) ^ 2 ∧
        q * W i + loss q C H * ‖x (i+1) - P i (x i)‖ ≤ W (i+1) := by
      have hh' (j : ℕ) (hj : j ≤ i) : a j ≤ R ∧ ‖x j‖ ≤ W j :=
        ⟨le_of_add_le_of_nonneg_left (h j hj).1 (norm_nonneg _), (h j hj).2⟩
      obtain ⟨hz, hp, hu, hx⟩ := hstep i hi hh'
      obtain ⟨hd, hd', hdR, hw⟩ := hsmall i hi
      obtain ⟨hu₀, hx₀⟩ := hh' i le_rfl
      have hai := ha i hi.le
      refine ⟨hz, hp, ?_, ?_⟩
      · have hm : max 0 (a (i+1) - q * a i) ≤ μ * ‖x i‖ :=
          max_le (by positivity) (by linarith only [hu, mul_le_mul_of_nonneg_right hq hai])
        linarith only [hm, hx, mul_le_mul_of_nonneg_right hd' hai, mul_nonneg hμ hai]
      · have he : ‖x (i+1) - P i (x i)‖ ≤ 2 * μ * W i := by
          linarith only [hx, hdR, mul_le_mul_of_nonneg_left hu₀ hd,
            mul_le_mul_of_nonneg_left hx₀ hμ]
        have hw' := (norm_nonneg _).trans hx₀
        linarith only [hw, mul_le_mul_of_nonneg_left he hl, mul_le_mul_of_nonneg_right hr.le hw']
    have ht (i : ℕ) (hi : i+H ≤ n)
        (h : ∀ j < i+H, a j + ‖x j‖ ≤ R ∧ ‖x j‖ ≤ W j) :
        terminal P H i (x i) ≤ q ^ H * ‖x i‖ := by
      refine (hprod i hi fun j hj =>
        ⟨le_of_add_le_of_nonneg_left (h j hj).1 (norm_nonneg _), (h j hj).2⟩).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hqH (norm_nonneg (x i))]
    simpa only [zero_mul, add_zero] using finite_horizon P hq' hc hH (by positivity)
      (by positivity) hR hh ha h₀ hW hs ht
  change _ ≤ M * A / (1 - r)
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n+1), M * A * r ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      obtain ⟨h, hw⟩ := hb i hi'
      have hui := h.trans ((mul_le_of_le_one_left hA (pow_le_one₀ hr' hr.le)).trans h₀)
      exact (hcost i hi' (le_of_add_le_of_nonneg_left hui (norm_nonneg _)) hw).trans
        ((mul_le_mul_of_nonneg_left h hM).trans_eq (by ring))
    _ ≤ _ := by
      rw [← Finset.mul_sum, le_div_iff₀ (sub_pos.mpr hr), mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hM hA)
        (by linarith only [geom_sum_mul r (n+1), pow_nonneg hr' (n+1)])

end Mettapedia.Analysis.WindowStability
