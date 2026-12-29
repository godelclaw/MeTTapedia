import Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel

/-!
# A finite variational inequality with zero atoms and subprobability tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {A X : Type*} [Fintype A] [Fintype X] {J : A → X → ℝ}
variable {E : A → X → Prop} {R : A → ℝ} {a : A} {x : X}

variable {f g : A → X → ℝ}

theorem atom {p q v t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (he : 0 < p → 0 < q ∧ 0 < v ∧ Real.log v = t) :
    p*t ≤ p*Real.log (p/q) + q*v - p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    simpa using mul_nonneg hq hv
  obtain ⟨hq,hv,rfl⟩ := he h
  have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq hv) h)
  rw [Real.log_div (mul_pos hq hv).ne' h.ne',Real.log_mul hq.ne' hv.ne'] at hh
  have hu := mul_le_mul_of_nonneg_left hh h.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at hu
  rw [Real.log_div h.ne' hq.ne']
  linarith only [hu]

/-- Each row may be tested with its own subprobability density against the
input marginal. Positivity is required only where that row puts mass. -/
theorem Joint.variational (h : Joint J)
    (hf : ∀ a x, 0 ≤ f a x) (hb : ∀ a, ∑ x, input J x * f a x ≤ 1)
    (hg : ∀ a x, 0 < J a x → 0 < f a x ∧ Real.log (f a x) = g a x) :
    (∑ a, ∑ x, J a x * g a x) ≤ information J := by
  refine sum_le_sum fun a _ => ?_
  have hi := h.choices.pos a
  have he (x : X) := atom (p := J a x) (q := choice J a * input J x)
    (t := g a x) (h.pos a x) (mul_nonneg hi (h.inputs.pos x)) (hf a x)
    (fun hp => ⟨mul_pos (hp.trans_le (h.le_choice a x)) (hp.trans_le (h.le_input a x)),
      hg a x hp⟩)
  have hh := sum_le_sum (s := univ) (fun x _ => he x)
  simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum] at hh
  have ht := mul_le_mul_of_nonneg_left (hb a) hi
  rw [mul_one] at ht
  change _ ≤ (∑ x, J a x * Real.log (J a x / (choice J a * input J x))) +
    choice J a * (∑ x, input J x * f a x) - choice J a at hh
  linarith only [hh,ht]

theorem Joint.info_nonneg (h : Joint J) : 0 ≤ information J := by
  simpa using h.variational (f := fun _ _ => 1) (g := fun _ _ => 0)
    (by simp) (fun _ => by simp [h.inputs.total]) (by simp)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
