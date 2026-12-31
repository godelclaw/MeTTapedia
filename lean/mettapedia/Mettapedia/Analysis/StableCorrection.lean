import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Removing a transient along a locally contracting orbit

A reference need only approach the limiting readout geometrically.
Contraction between nearby points extends the series to a tube around
the reference. No bound on distances between different reference balls
is required. The series gives a correction at the current state and an
error estimate when the next state is perturbed.
-/

set_option autoImplicit false
noncomputable section
open Function Finset

namespace Mettapedia.Analysis.StableCorrection

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]

/-- Points in relation use one common local estimate. -/
structure Local (T : X → X) (A : X → E) (R : X → X → Prop) (q L : ℝ) : Prop where
  rate : 0 ≤ q
  lt : q < 1
  nonneg : 0 ≤ L
  stable : ∀ ⦃x y⦄, R x y → R (T x) (T y)
  contract : ∀ ⦃x y⦄, R x y → dist (T x) (T y) ≤ q * dist x y
  read : ∀ ⦃x y⦄, R x y → ‖A x - A y‖ ≤ L * dist x y

/-- Here the limiting value has already been subtracted from the readout. -/
def correction (T : X → X) (A : X → E) (x : X) := ∑' k : ℕ, A (T^[k] x)

variable {T : X → X} {A : X → E} {R : X → X → Prop} {q L C : ℝ} {x y : X}

theorem Local.orbit (h : Local T A R q L) (hr : R x y) (k : ℕ) :
    R (T^[k] x) (T^[k] y) ∧ dist (T^[k] x) (T^[k] y) ≤ q ^ k * dist x y := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact ⟨h.stable ih.1, (h.contract ih.1).trans
      (mul_le_mul_of_nonneg_left ih.2 h.rate)⟩

theorem Local.difference (h : Local T A R q L) (hr : R x y) (k : ℕ) :
    ‖A (T^[k] x) - A (T^[k] y)‖ ≤ L * dist x y * q ^ k := by
  obtain ⟨hk,he⟩ := h.orbit hr k
  exact (h.read hk).trans ((mul_le_mul_of_nonneg_left he h.nonneg).trans_eq (by ring))

/-- The factor on the reference may use the larger of the two rates. -/
theorem Local.from_reference (h : Local T A R q L) (hr : R x y)
    (hy : ∀ k : ℕ, ‖A (T^[k] y)‖ ≤ C * q ^ k) (k : ℕ) :
    ‖A (T^[k] x)‖ ≤ (L * dist x y + C) * q ^ k := by
  rw [add_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.difference hr k) (hy k))

variable [CompleteSpace E]

lemma series {u : ℕ → E} (hq : 0 ≤ q) (hl : q < 1)
    (he : ∀ k : ℕ, ‖u k‖ ≤ C * q ^ k) :
    Summable u ∧ ‖∑' k, u k‖ ≤ C / (1 - q) := by
  have hh := (summable_geometric_of_lt_one hq hl).mul_left C
  have hu := Summable.of_norm_bounded hh he
  have hn : Summable (fun k => ‖u k‖) :=
    Summable.of_norm_bounded hh (fun k => by simpa using he k)
  refine ⟨hu, ((norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum he hh)).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hl, div_eq_mul_inv]

omit [PseudoMetricSpace X] in
/-- Explicit truncation estimate including the first iterate. -/
theorem truncate (hq : 0 ≤ q) (hl : q < 1)
    (hx : ∀ k : ℕ, ‖A (T^[k] x)‖ ≤ C * q ^ k) (m : ℕ) :
    ‖correction T A x - ∑ k ∈ range m, A (T^[k] x)‖ ≤ C * q ^ m / (1 - q) := by
  have he : correction T A x - ∑ k ∈ range m, A (T^[k] x) =
      correction T A (T^[m] x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← sub_sub, ih, iterate_succ_apply']
      have ht : ∀ k, ‖A (T^[k] (T^[m] x))‖ ≤ (C * q ^ m) * q ^ k := by
        intro k
        rw [← iterate_add_apply, mul_assoc, ← pow_add, add_comm m]
        exact hx _
      unfold correction
      rw [(series hq hl ht).1.tsum_eq_zero_add]
      simp only [iterate_zero_apply, iterate_succ_apply, add_sub_cancel_left]
  rw [he]
  refine (series hq hl ?_).2
  intro k
  rw [← iterate_add_apply, mul_assoc, ← pow_add, add_comm m]
  exact hx _

/-- Apply the exact shift to an inexact step. No convergence assumption
on the second orbit is needed. -/
theorem Local.defect (h : Local T A R q L) (hr : R (T x) y)
    (hx : ∀ k : ℕ, ‖A (T^[k] x)‖ ≤ C * q ^ k) :
    ‖correction T A x - A x - correction T A y‖ ≤ L * dist (T x) y / (1 - q) := by
  have hu := (series h.rate h.lt hx).1
  have ht : Summable (fun k => A (T^[k] (T x))) := by
    simpa only [iterate_succ_apply] using (summable_nat_add_iff 1).mpr hu
  obtain ⟨hs,hb⟩ := series h.rate h.lt (h.difference hr)
  have hy : Summable (fun k => A (T^[k] y)) := by
    simpa only [sub_sub_cancel] using ht.sub hs
  unfold correction
  rw [hu.tsum_eq_zero_add]
  simp only [iterate_zero_apply, iterate_succ_apply, add_sub_cancel_left]
  rw [← ht.tsum_sub hy]
  exact hb

end Mettapedia.Analysis.StableCorrection
