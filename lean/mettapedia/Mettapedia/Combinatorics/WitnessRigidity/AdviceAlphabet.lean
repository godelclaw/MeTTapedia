import Mettapedia.Combinatorics.WitnessRigidity.AdviceInformation

/-!
# Finite advice alphabets and independent random choices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {A X : Type*} [Fintype A] [Fintype X] {J : A → X → ℝ}
variable {E : A → X → Prop} {R : A → ℝ} {a : A} {x : X}

theorem Joint.nonempty (h : Joint J) : Nonempty A := by
  by_contra hn
  have he := h.total
  rw [mass,show (univ : Finset A) = ∅ from eq_empty_of_forall_notMem (fun a _ => hn ⟨a⟩),sum_empty] at he
  exact zero_ne_one he

theorem Joint.row_bound (h : Joint J) (a : A) :
    (∑ x, J a x * Real.log (J a x / (choice J a * input J x))) ≤
      choice J a * Real.log (1 / choice J a) := by
  have he (x : X) : J a x * Real.log (J a x / (choice J a * input J x)) ≤
      J a x * Real.log (1 / choice J a) := by
    rcases (h.pos a x).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,zero_mul]
    have ha := hp.trans_le (h.le_choice a x)
    have hx := hp.trans_le (h.le_input a x)
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply Real.log_le_log (div_pos hp (mul_pos ha hx))
    rw [div_le_div_iff₀ (mul_pos ha hx) ha,one_mul,mul_comm (J a x)]
    exact mul_le_mul_of_nonneg_left (h.le_input a x) ha.le
  exact (sum_le_sum (s := univ) (fun x _ => he x)).trans_eq (sum_mul ..).symm

theorem Joint.info_le_log (h : Joint J) : information J ≤ Real.log (Fintype.card A) := by
  let n : ℝ := Fintype.card A
  have : Nonempty A := h.nonempty
  have hn : 0 < n := by unfold n;exact_mod_cast Fintype.card_pos
  have he (a : A) : choice J a * Real.log (1 / choice J a) ≤
      choice J a * Real.log n + (1/n - choice J a) := by
    rcases (h.choices.pos a).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,zero_mul,sub_zero,zero_add]
      exact (one_div_pos.mpr hn).le
    have hu := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hn) hp)
    rw [Real.log_div (one_div_pos.mpr hn).ne' hp.ne',Real.log_div one_ne_zero hn.ne'] at hu
    have hv := mul_le_mul_of_nonneg_left hu hp.le
    rw [mul_sub,mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hv
    rw [Real.log_div one_ne_zero hp.ne']
    linarith only [hv]
  have ht := sum_le_sum (s := univ) (fun a _ => (h.row_bound a).trans (he a))
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,h.choices.total,sum_const,card_univ,
    nsmul_eq_mul] at ht
  change _ ≤ 1 * Real.log n + (n * (1/n) - 1) at ht
  rwa [mul_one_div_cancel hn.ne',sub_self,add_zero,one_mul] at ht

theorem Joint.independent (h : Joint J)
    (hi : ∀ a x, J a x = choice J a * input J x) : information J = 0 := by
  unfold information
  refine sum_eq_zero fun a _ => sum_eq_zero fun x _ => ?_
  rw [← hi]
  rcases (h.pos a x).eq_or_lt with he|he
  · rw [← he,zero_mul]
  · rw [div_self he.ne',Real.log_one,mul_zero]

theorem Joint.independent_rate (h : Joint J)
    (hi : ∀ a x, J a x = choice J a * input J x)
    {u : ℝ} (he : ∀ a, bulk (input J) (E a) ≤ u) : success J E ≤ u := by
  have ht (a : A) : bulk (J a) (E a) ≤ choice J a * u := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (he a) (h.choices.pos a))
    rw [bulk,bulk,mul_sum]
    exact sum_congr rfl fun x _ => by by_cases hx : E a x <;> simp [keep,hx,hi a x]
  have hu := sum_le_sum (s := univ) (fun a _ => ht a)
  rwa [← sum_mul,h.choices.total,one_mul] at hu

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
