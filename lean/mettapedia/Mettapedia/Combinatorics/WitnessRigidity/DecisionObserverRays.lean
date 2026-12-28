import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverSigns

/-!
# Dominant actions and positive rays classify binary comparisons
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {a b : I → ℝ} {i j : I}

def Compatible (a b : I → ℝ) :=
  a = 0 ∨ b = 0 ∨ (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) ∨
    ∃ c : ℝ, 0 < c ∧ b = c • a

theorem Coherent.classify (h : Coherent a b) : Compatible a b := by
  by_cases hn : ∀ i, 0 ≤ (a+b) i
  · exact Or.inr (Or.inr (Or.inl ⟨fun i => h.positive (hn i),
      fun i => h.symm.positive (by rw [add_comm]; exact hn i)⟩))
  by_cases hp : ∀ i, (a+b) i ≤ 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun i => h.negative (hp i),
      fun i => h.symm.negative (by rw [add_comm]; exact hp i)⟩)))
  push Not at hn hp
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,hi⟩ := hp
  have he (k) : a k * b i = a i * b k := by
    have hh := h.align hi hj k
    simp only [Pi.add_apply] at hh
    linarith
  have ha := h.positive (i := i) hi.le
  have hb := h.symm.positive (i := i) (by rw [add_comm]; exact hi.le)
  change 0 < a i + b i at hi
  rcases ha.eq_or_lt with hz|hh
  · left
    funext k
    apply mul_right_cancel₀ (show b i ≠ 0 by linarith)
    rw [he,← hz,Pi.zero_apply,zero_mul,zero_mul]
  right
  rcases hb.eq_or_lt with hz|hg
  · left
    funext k
    apply mul_left_cancel₀ hh.ne'
    rw [← he,← hz,Pi.zero_apply,mul_zero,mul_zero]
  right; right; right
  refine ⟨b i / a i,div_pos hg hh,?_⟩
  funext k
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hh.ne',mul_comm,← he,mul_comm]

theorem compatible_iff : Coherent a b ↔ Compatible a b := by
  refine ⟨Coherent.classify,?_⟩
  rintro (rfl|rfl|⟨ha,hb⟩|⟨ha,hb⟩|⟨c,hc,rfl⟩) s p hp
  · simp [cost]
  · simp [cost]
  · exact mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hp i) (ha i))
      (sum_nonneg fun i _ => mul_nonneg (hp i) (hb i))
  · exact mul_nonneg_of_nonpos_of_nonpos (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp i) (ha i)) (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp i) (hb i))
  have he : cost s p (c • a) = c * cost s p a := by
    simp [cost,mul_sum,mul_left_comm c]
  rw [he,mul_left_comm]
  exact mul_nonneg hc.le (mul_self_nonneg _)

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
