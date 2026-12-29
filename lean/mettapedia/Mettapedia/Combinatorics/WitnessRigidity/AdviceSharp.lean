import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mettapedia.Combinatorics.WitnessRigidity.AdviceAlphabet

/-!
# Binary entropy and equality for posteriors given by conditioning
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {A X : Type*} [Fintype A] [Fintype X] {J : A → X → ℝ}
variable {E : A → X → Prop} {R : A → ℝ} {a : A} {x : X}

theorem entropy_eq (p : ℝ) : entropy p = Real.binEntropy p := by
  simp only [entropy,Real.binEntropy,Real.log_inv]
  ring

theorem Joint.linear_rate (h : Joint J) (E : A → X → Prop) {t : ℝ}
    (ht : ∀ a, bulk (input J) (E a) ≤ Real.exp (-t)) :
    success J E * t ≤ information J + Real.log 2 :=
  (h.common_rate E ht).trans (add_le_add_right
    (by rw [entropy_eq]; exact Real.binEntropy_le_log_two) _)

/-- Saturation when observing the choice only conditions the input law on
the selected event. Overlaps among the events are allowed. -/
theorem Joint.saturated (h : Joint J) (E : A → X → Prop)
    (ht : ∀ a x, J a x ≠ 0 → E a x)
    (he : ∀ a x, J a x ≠ 0 →
      J a x * bulk (input J) (E a) = choice J a * input J x) :
    success J E = 1 ∧ information J =
      ∑ a, choice J a * (-Real.log (bulk (input J) (E a))) := by
  constructor
  · rw [← h.total]
    exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by
      by_cases hx : J a x = 0
      · simp [keep,hx]
      · simp [keep,ht a x hx]
  · refine sum_congr rfl fun a _ => ?_
    conv_rhs => lhs;unfold choice
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : J a x = 0
    · simp [hx]
    rw [← he a x hx,← Real.log_inv,div_mul_eq_div_div,div_self hx,one_div]

/-- A useful sufficient condition for the event inequality with dependent
choices. The unconditioned reference measure is always the input marginal. -/
theorem Joint.certain (h : Joint J) (E : A → X → Prop) {t : ℝ}
    (ht : ∀ a, bulk (input J) (E a) ≤ Real.exp (-t))
    (he : success J E = 1) : t ≤ information J := by
  simpa only [he,one_mul,entropy_eq,Real.binEntropy_one,add_zero] using h.common_rate E ht

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
