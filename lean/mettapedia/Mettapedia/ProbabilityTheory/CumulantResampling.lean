import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Resampling in a joint cumulant

Distinguish one variable and index the other variables by a finite set.
The squarefree coefficients of the derivative of the logarithm are the
quotient of the marked and unmarked moment series. A change in the
distinguished variable independent of the others affects only the empty
coefficient. For product choices this gives a bound in terms of variation
under resampling just the coordinates read by the other variables.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped BigOperators

namespace Mettapedia.ProbabilityTheory.CumulantResampling

variable {ι : Type*} [DecidableEq ι]

private theorem proper {s t : Finset ι} (h : t ∈ s.powerset.erase s) : t ⊂ s :=
  Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp h).2, (mem_erase.mp h).1⟩

/-- Coefficients of the marked series divided by the unmarked series,
whose constant coefficient is understood to be one. -/
def coeff (m a : Finset ι → ℂ) (s : Finset ι) : ℂ :=
  a s - ∑ t ∈ (s.powerset.erase s).attach, coeff m a t.val * m (s \ t.val)
termination_by s.card
decreasing_by exact card_lt_card (proper t.property)

theorem coeff_eq (m a : Finset ι → ℂ) (s : Finset ι) :
    coeff m a s = a s - ∑ t ∈ s.powerset.erase s, coeff m a t * m (s \ t) := by
  rw [coeff, sum_attach _ (fun t => coeff m a t * m (s \ t))]

/-- Multiplication by the unmarked series reconstructs every marked moment. -/
theorem reconstruct {m : Finset ι → ℂ} (hm : m ∅ = 1) (a : Finset ι → ℂ) (s : Finset ι) :
    ∑ t ∈ s.powerset, coeff m a t * m (s \ t) = a s := by
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : s ⊆ s)), Finset.sdiff_self, hm, mul_one]
  conv_lhs => rhs; rw [coeff_eq]
  ring

/-- An independent contribution changes the quotient by a constant. -/
theorem coeff_sub_independent {m a b : Finset ι → ℂ} (hm : m ∅ = 1)
    (c : ℂ) (hab : ∀ t, a t - b t = c * m t) (s : Finset ι) (hs : s.Nonempty) :
    coeff m a s = coeff m b s := by
  suffices ∀ t, coeff m a t - coeff m b t = if t = ∅ then c else 0 by
    exact sub_eq_zero.mp (by simpa [hs.ne_empty] using this s)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rw [coeff_eq, coeff_eq, sub_sub_sub_comm, hab, ← sum_sub_distrib]
    rcases t.eq_empty_or_nonempty with h|h
    · simp [h,hm]
    have ht (u : Finset ι) (hu : u ∈ t.powerset.erase t) :
        coeff m a u * m (t \ u) - coeff m b u * m (t \ u) =
          if u = ∅ then c * m (t \ u) else 0 := by
      rw [← sub_mul, ih u (proper hu)]
      split <;> simp
    rw [sum_congr rfl ht, sum_ite_eq']
    simp [h.ne_empty, Ne.symm h.ne_empty]

private lemma powerset_bound (s : Finset ι) {b : ℝ} (hb : 4 * (s.card : ℝ) ≤ b)
    (hb' : 1 ≤ b) : 1 + 2 * ∑ t ∈ s.powerset.erase s, b^t.card ≤ 2*b^s.card := by
  have he : (∑ t ∈ s.powerset.erase s, b^t.card) + b^s.card = (1+b)^s.card := by
    rw [sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : s ⊆ s))]
    simpa using (prod_one_add (f := fun _ => b) s).symm
  have hs (n : ℕ) : (1+b)^n * (1 + b - n) ≤ b^n * (1+b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [pow_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ b by linarith),
        mul_nonneg (show 0 ≤ (1+b)^n by positivity) (show 0 ≤ (n:ℝ) by positivity)]
  have hx : 3 * (1+b)^s.card ≤ 4 * b^s.card := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+b by linarith)
    nlinarith [hs s.card, show 0 ≤ (1+b)^s.card by positivity, mul_le_mul_of_nonneg_left hb
      (show 0 ≤ (1+b)^s.card by positivity)]
  linarith [one_le_pow₀ (n := s.card) hb']

/-- The order bound charges the size of the distinguished factor once.
All other envelopes are multiplicative, and can vanish. -/
theorem norm_coeff_le (m a : Finset ι → ℂ) (s : Finset ι) (w : ι → ℝ)
    {b M : ℝ} (hb : 4 * (s.card : ℝ) ≤ b) (hb' : 1 ≤ b) (hM : 0 ≤ M)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ t, ‖m t‖ ≤ ∏ i ∈ t, w i)
    (ha : ∀ t, ‖a t‖ ≤ M * ∏ i ∈ t, w i) :
    ‖coeff m a s‖ ≤ 2 * b^s.card * (M * ∏ i ∈ s, w i) := by
  have hpos (t : Finset ι) : 0 ≤ ∏ i ∈ t, w i := prod_nonneg (fun i _ => hw i)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [coeff_eq]
    refine (norm_sub_le _ _).trans ?_
    have hb0 : 0 ≤ b := by linarith
    have hu (t : Finset ι) (ht : t ∈ s.powerset.erase s) :
        ‖coeff m a t * m (s \ t)‖ ≤ b^t.card * (2 * (M * ∏ i ∈ s, w i)) := by
      have hh := proper ht
      have hc : 4 * (t.card : ℝ) ≤ b := le_trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_lt_card hh).le) (by norm_num)) hb
      rw [norm_mul]
      refine (mul_le_mul (ih t hh hc) (hm _) (norm_nonneg _) (by
        have := hpos t
        positivity)).trans ?_
      rw [← prod_sdiff (f := w) (Finset.ssubset_iff_subset_ne.mp hh).1]
      exact le_of_eq (by ring)
    refine (add_le_add (ha s)
      ((norm_sum_le _ _).trans (sum_le_sum hu))).trans ?_
    rw [← sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right (powerset_bound s hb hb')
      (show 0 ≤ M * ∏ i ∈ s, w i from mul_nonneg hM (hpos _))]

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Variables other than the distinguished one need only read X. -/
def moments (f : ι → X → ℂ) (s : Finset ι) : ℂ :=
  𝔼 x, ∏ i ∈ s, f i x

def marked (f : ι → X → ℂ) (g : X → Y → ℂ) (s : Finset ι) : ℂ :=
  𝔼 x, 𝔼 y, g x y * ∏ i ∈ s, f i x

/-- Average the change of the distinguished factor when X alone is resampled. -/
def change (g : X → Y → ℂ) (x : X) (y : Y) : ℂ :=
  𝔼 x', (g x y - g x' y)

variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
theorem resample (f : ι → X → ℂ) (g : X → Y → ℂ) (s : Finset ι) (hs : s.Nonempty) :
    coeff (moments f) (marked f g) s =
    coeff (moments f) (marked f (change g)) s := by
  refine coeff_sub_independent (by simp [moments])
    (𝔼 y, 𝔼 x, g x y) ?_ s hs
  intro t
  simp only [marked, change, expect_sub_distrib, Fintype.expect_const, moments]
  rw [← expect_sub_distrib, mul_expect]
  apply expect_congr rfl
  intro x _
  rw [← expect_sub_distrib, expect_mul]
  apply expect_congr rfl
  intro y _
  ring

private lemma norm_avg {a : X → ℂ} {M : ℝ} (h : ∀ x, ‖a x‖ ≤ M) :
    ‖𝔼 x, a x‖ ≤ M :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty (fun x _ => h x))

/-- The order constant is independent of the number of auxiliary coordinates.
In particular exact invariance of the sum g suffices even if its individual
summands are large. -/
theorem norm_le_of_resampling (f : ι → X → ℂ) (g : X → Y → ℂ)
    (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ)
    (hw : ∀ i x, ‖f i x‖ ≤ w i) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x x' y, ‖g x y - g x' y‖ ≤ M) :
    ‖coeff (moments f) (marked f g) s‖ ≤
      2 * (4 * (s.card : ℝ))^s.card * (M * ∏ i ∈ s, w i) := by
  have hn : ∀ i, 0 ≤ w i := fun i =>
    (norm_nonneg _).trans (hw i (Classical.arbitrary X))
  have hf (x : X) (t : Finset ι) :
      ‖∏ i ∈ t, f i x‖ ≤ ∏ i ∈ t, w i := by
    rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hw i x)
  rw [resample f g s hs]
  apply norm_coeff_le _ _ _ _ le_rfl _ hM hn
  · intro t
    exact norm_avg fun x => hf x t
  · intro t
    apply norm_avg
    intro x
    apply norm_avg
    intro y
    rw [norm_mul]
    exact mul_le_mul (norm_avg fun x' => hg x x' y) (hf x t) (norm_nonneg _) hM
  · have hc : (1:ℝ) ≤ s.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hs)
    linarith

omit [Nonempty X] [Nonempty Y] in
theorem sum_coeff {κ : Type*} (f : ι → X → ℂ) (g : κ → X → Y → ℂ)
    (s : Finset ι) (D : Finset κ) :
    ∑ i ∈ D, coeff (moments f) (marked f (g i)) s =
    coeff (moments f) (marked f fun x y => ∑ i ∈ D, g i x y) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    simp_rw [coeff_eq (s := s)]
    rw [sum_sub_distrib, sum_comm (s := D)]
    congr 1
    · simp only [marked, sum_mul, expect_sum_comm]
    · refine sum_congr rfl fun t ht => ?_
      rw [← sum_mul, ih t (proper ht)]

/-- Cancellation is measured after summing all terms in the distinguished slot. -/
theorem norm_sum_le_of_resampling {κ : Type*} (f : ι → X → ℂ) (g : κ → X → Y → ℂ)
    (s : Finset ι) (hs : s.Nonempty) (D : Finset κ) (w : ι → ℝ)
    (hw : ∀ i x, ‖f i x‖ ≤ w i) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x x' y, ‖(∑ i ∈ D, g i x y) - ∑ i ∈ D, g i x' y‖ ≤ M) :
    ‖∑ i ∈ D, coeff (moments f) (marked f (g i)) s‖ ≤
      2 * (4 * (s.card : ℝ))^s.card * (M * ∏ i ∈ s, w i) := by
  rw [sum_coeff]
  exact norm_le_of_resampling f _ s hs w hw hM hg

end Mettapedia.ProbabilityTheory.CumulantResampling
