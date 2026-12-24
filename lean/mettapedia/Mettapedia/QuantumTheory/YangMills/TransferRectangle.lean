import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Rectangles from two cuts of a transfer trace

A charged path in a slice gives a trace with two positive spectral
families, one on the part with the path endpoints and one on the
complement. Convexity holds all the way to a full period, allowing
zero eigenvalues. The second cut may have a different spectrum.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.QuantumTheory.YangMills.TransferRectangle

variable {N h : ℕ} {x y : ℝ}

/-- The tangent estimate even when the second weight is larger. -/
theorem power (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) - y^(k+1) ≤ ((k:ℝ)+1) * (x^(k+1) - x^k * y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : 0 ≤ (y^(k+1) - x^(k+1)) * (y - x) := by
      rcases le_total x y with h|h
      · exact mul_nonneg (sub_nonneg.mpr (by gcongr)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by gcongr)) (sub_nonpos.mpr h)
    rw [Nat.cast_succ, pow_succ x (k+1), pow_succ y (k+1)]
    have he := mul_le_mul_of_nonneg_left ih hx
    rw [pow_succ x k] at he ht ⊢
    linarith only [he, ht]

theorem member (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : h ≤ N) :
    x^N - x^(N-h) * y^h ≤ (h:ℝ) * (x^N - x^(N-1) * y) := by
  cases h with
  | zero => simp
  | succ k =>
    have a := mul_le_mul_of_nonneg_left (power hx hy k) (pow_nonneg hx (N-(k+1)))
    rw [mul_sub, ← pow_add, Nat.sub_add_cancel hh, mul_left_comm, mul_sub,
      ← pow_add, Nat.sub_add_cancel hh, ← mul_assoc, ← pow_add,
      show N - (k+1) + k = N-1 by omega] at a
    rwa [Nat.cast_succ]

/-- The nonnegative spectral weights can include a common normalization
as well as individual squared matrix elements. -/
structure Cut (N : ℕ) (f : ℕ → ℝ) where
  ι : Type
  x : ι → ℝ
  y : ι → ℝ
  w : ι → ℝ
  hx : ∀ i, 0 ≤ x i
  hy : ∀ i, 0 ≤ y i
  hw : ∀ i, 0 ≤ w i
  expand : ∀ k ≤ N, HasSum (fun i ↦ w i * (x i ^ (N-k) * y i ^ k)) (f k)

variable {f : ℕ → ℝ}

theorem Cut.loss (c : Cut N f) (hn : 1 ≤ N) (hh : h ≤ N) :
    f 0 - f h ≤ (h:ℝ) * (f 0 - f 1) := by
  refine hasSum_le (fun i ↦ ?_) ((c.expand 0 (Nat.zero_le _)).sub (c.expand h hh))
    (((c.expand 0 (Nat.zero_le _)).sub (c.expand 1 hn)).mul_left (h:ℝ))
  simp only [Nat.sub_zero, pow_zero, mul_one, pow_one]
  rw [← mul_sub, ← mul_sub, mul_left_comm (h:ℝ)]
  exact mul_le_mul_of_nonneg_left (member (c.hx i) (c.hy i) hh) (c.hw i)

/-- The two strips being cut need agree only at the shared corner.
Lengths equal to either full period are allowed. -/
theorem area {M a : ℕ} {g : ℕ → ℝ} (t : Cut N f) (s : Cut M g)
    (ht : 1 ≤ N) (hs : 1 ≤ M) (hh : h ≤ N) (ha : a ≤ M)
    (hf : f 0 = 1) (hg : g 0 = 1) (hc : f 1 = g a) :
    1 - f h ≤ (h:ℝ) * a * (1 - g 1) := by
  have ht' := t.loss ht hh
  have hs' := s.loss hs ha
  rw [hf,hc] at ht'
  rw [hg] at hs'
  rw [mul_assoc]
  exact ht'.trans (mul_le_mul_of_nonneg_left hs' (by positivity))

end Mettapedia.QuantumTheory.YangMills.TransferRectangle
