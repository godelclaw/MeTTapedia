import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Truncating a sequence of orthogonal extractions

At each step retain one component and charge the other at squared rate r.
The error after keeping fewer than k charged steps is bounded in terms
of r to the power k and the norm lost in the actual evolution. The
number of steps does not enter the multiplier. Cancellation within
each class of histories is preserved.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace Mettapedia.Analysis.ResponseExtraction

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- The two maps in one transition. -/
structure Step (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  low : X →ₗ[ℝ] Y
  high : X →ₗ[ℝ] Y
  cost : X → ℝ

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The mixed estimate allows two different inputs. In a projection
decomposition cost is the squared norm off the retained space. -/
def Step.Valid (S : Step X Y) (r : ℝ) : Prop :=
  (∀ x, 0 ≤ S.cost x) ∧ S.cost 0 = 0 ∧
  ∀ x y, ‖S.low x + S.high y‖^2 + S.cost x ≤
    ‖x‖^2 + r * S.cost y

variable (T : ∀ i, Step (E i) (E (i+1)))

def evolve (x : E 0) : (i : ℕ) → E i
  | 0 => x
  | i+1 => (T i).low (evolve x i) + (T i).high (evolve x i)

/-- Keep histories with strictly fewer than k high steps.
The field space may change at every transition. -/
def keep (x : E 0) : (i k : ℕ) → E i
  | _, 0 => 0
  | 0, _+1 => x
  | i+1, k+1 => (T i).low (keep x i (k+1)) + (T i).high (keep x i k)

def error (x : E 0) (i k : ℕ) := evolve T x i - keep T x i k

theorem error_step (x : E 0) (i k : ℕ) :
    error T x (i+1) (k+1) =
    (T i).low (error T x i (k+1)) + (T i).high (error T x i k) := by
  simp only [error, keep, evolve, map_sub]
  abel

theorem all (x : E 0) (n k : ℕ) (h : n < k) : keep T x n k = evolve T x n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact (lt_irrefl _ h).elim
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ k =>
      have h' := Nat.lt_of_succ_lt_succ h
      rw [keep, ih (k+1) (Nat.lt_succ_of_lt h'), ih k h', evolve]

variable {r : ℝ} {n : ℕ}

theorem lossy (x : E 0) (h : ∀ i < n, (T i).Valid r) :
    ‖evolve T x n‖^2 + (1-r) * (∑ i ∈ range n, (T i).cost (evolve T x i)) ≤ ‖x‖^2 := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    specialize ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hm := (h n (Nat.lt_succ_self _)).2.2 (evolve T x n) (evolve T x n)
    rw [sum_range_succ, evolve]
    linarith only [ih, hm]

def expense (x : E 0) (n k : ℕ) :=
  ∑ i ∈ range n, (T i).cost (error T x i k)

theorem cascade (x : E 0) (k : ℕ) (h : ∀ i < n, (T i).Valid r) :
    ‖error T x n (k+1)‖^2 + expense T x n (k+1) ≤ r * expense T x n k := by
  induction n with
  | zero => simp [error, keep, evolve, expense]
  | succ n ih =>
    specialize ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hm := (h n (Nat.lt_succ_self _)).2.2 (error T x n (k+1)) (error T x n k)
    unfold expense at *
    rw [sum_range_succ, sum_range_succ, error_step]
    linarith only [ih, hm]

private theorem expense_le (x : E 0) (k : ℕ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (h : ∀ i < n, (T i).Valid r) :
    (1-r) * expense T x n k ≤ r^k * (‖x‖^2 - ‖evolve T x n‖^2) := by
  induction k with
  | zero =>
    simp only [expense, error, keep, sub_zero, pow_zero, one_mul]
    linarith only [lossy T x h]
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_left (cascade T x k h) (sub_nonneg.mpr hu)
    rw [pow_succ]
    linarith only [hm, mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg ‖error T x n (k+1)‖),
      mul_le_mul_of_nonneg_right ih hr]

/-- Simultaneous control of the final truncation error and the squared
costs of errors at intermediate steps. -/
theorem quantitative (x : E 0) (k : ℕ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (h : ∀ i < n, (T i).Valid r) :
    (1-r) * (‖error T x n (k+1)‖^2 + expense T x n (k+1)) ≤
      r^(k+1) * (‖x‖^2 - ‖evolve T x n‖^2) := by
  rw [pow_succ r]
  linarith only [mul_le_mul_of_nonneg_right (expense_le T x k hr hu h) hr,
    mul_le_mul_of_nonneg_left (cascade T x k h) (sub_nonneg.mpr hu)]

/-- The factor on the squared loss has no dependence on the depth. -/
theorem truncate (x : E 0) {k : ℕ} (hk : 0 < k) (hr : 0 ≤ r) (hu : r < 1)
    (h : ∀ i < n, (T i).Valid r) :
    ‖evolve T x n - keep T x n k‖^2 ≤
      r^k / (1-r) * (‖x‖^2 - ‖evolve T x n‖^2) := by
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    have hn : 0 ≤ expense T x n (k+1) :=
      sum_nonneg fun i hi ↦ (h i (mem_range.mp hi)).1 _
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hu)]
    change ‖error T x n (k+1)‖^2 * _ ≤ _
    linarith only [quantitative T x k hr hu.le h, mul_nonneg (sub_nonneg.mpr hu.le) hn]

section Construction

variable {Z H : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ Z] [InnerProductSpace ℝ H]

open scoped RealInnerProductSpace

/-- The projections may take values in a larger space, for instance the
joint space of two successive fields. -/
def project (P Q : X →ₗ[ℝ] Z) (A : Z →ₗ[ℝ] H) : Step X H :=
  ⟨A.comp P, A.comp Q, fun x ↦ ‖Q x‖^2⟩

/-- A reverse conditional variance estimate implies a contraction on
the forward high modes. The squared rate is Γ/(1+Γ). -/
theorem of_reverse {Γ : ℝ} (hΓ : 0 < Γ) (P Q : X →ₗ[ℝ] Z)
    (A : Z →ₗ[ℝ] H) (L R : H → Z)
    (hs : ∀ x, ‖P x‖^2 + ‖Q x‖^2 = ‖x‖^2)
    (hl : ∀ x h, ⟪A (P x), h⟫ = ⟪P x, L h⟫)
    (hr : ∀ x h, ⟪A (Q x), h⟫ = ⟪Q x, R h⟫)
    (he : ∀ h, ‖R h‖^2 ≤ Γ * (‖h‖^2 - ‖L h‖^2 - ‖R h‖^2)) :
    (project P Q A).Valid (Γ / (1 + Γ)) := by
  refine ⟨fun _ ↦ sq_nonneg _, by simp [project], ?_⟩
  intro x y
  let z := A (P x) + A (Q y)
  let r := Γ / (1 + Γ)
  have hr0 : 0 < r := by unfold r; positivity
  have ha : r * ‖L z‖^2 + ‖R z‖^2 ≤ r * ‖z‖^2 := by
    unfold r
    field_simp
    linarith only [he z]
  have hb : ‖z‖^2 ≤ ‖P x‖ * ‖L z‖ + ‖Q y‖ * ‖R z‖ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪A (P x) + A (Q y), z⟫ ≤ _
    rw [inner_add_left, hl, hr]
    exact add_le_add ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  have hc : ‖z‖^2 ≤ ‖P x‖^2 + r * ‖Q y‖^2 := by
    apply le_of_mul_le_mul_left _ hr0
    linarith only [ha, mul_le_mul_of_nonneg_left hb hr0.le,
      mul_nonneg hr0.le (sq_nonneg (‖P x‖ - ‖L z‖)), sq_nonneg (r * ‖Q y‖ - ‖R z‖)]
  change ‖z‖^2 + ‖Q x‖^2 ≤ ‖x‖^2 + r * ‖Q y‖^2
  linarith only [hc, hs x]

end Construction

end Mettapedia.Analysis.ResponseExtraction
