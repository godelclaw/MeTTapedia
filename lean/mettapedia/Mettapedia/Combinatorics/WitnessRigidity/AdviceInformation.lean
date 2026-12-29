import Mettapedia.Combinatorics.WitnessRigidity.AdviceEvent

/-!
# Success, mutual information, and the price of an observed event
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {A X : Type*} [Fintype A] [Fintype X] {J : A → X → ℝ}
variable {E : A → X → Prop} {R : A → ℝ} {a : A} {x : X}

theorem Joint.score_sum (h : Joint J) (E : A → X → Prop) (R : A → ℝ) :
    (∑ a, ∑ x, J a x * score E R (success J E) a x) =
      (∑ a, bulk (J a) (E a) * R a) - entropy (success J E) := by
  let p := success J E
  have he (a : A) (x : X) : J a x * score E R p a x =
      keep (J a) (E a) x * R a + keep (J a) (E a) x * Real.log p +
      keep (J a) (fun x => ¬ E a x) x * Real.log (1-p) := by
    by_cases hx : E a x <;> simp [keep,score,hx,mul_add]
  calc
    _ = (∑ a, bulk (J a) (E a) * R a) + p * Real.log p +
        success J (fun a x => ¬ E a x) * Real.log (1-p) := by
      change (∑ a, ∑ x, J a x * score E R p a x) = _
      simp only [he,sum_add_distrib]
      simp only [p,success,bulk,sum_mul]
    _ = _ := by rw [h.complement]; unfold entropy p; ring

/-- An outcome with exceptionally small prior probability can be selected
often only by paying information about the input. All logs are natural. -/
theorem Joint.event_bound (h : Joint J) (hr : Rare (input J) E R) :
    (∑ a, bulk (J a) (E a) * R a) ≤ information J + entropy (success J E) := by
  have ht := h.test hr
  rwa [h.score_sum,sub_le_iff_le_add] at ht

theorem Joint.common_rate (h : Joint J) (E : A → X → Prop) {t : ℝ}
    (ht : ∀ a, bulk (input J) (E a) ≤ Real.exp (-t)) :
    success J E * t ≤ information J + entropy (success J E) := by
  have hr : Rare (input J) E (fun _ => t) := by
    intro a
    apply (mul_le_mul_of_nonneg_right (ht a) (Real.exp_pos t).le).trans
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  simpa only [success,sum_mul] using h.event_bound hr

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
