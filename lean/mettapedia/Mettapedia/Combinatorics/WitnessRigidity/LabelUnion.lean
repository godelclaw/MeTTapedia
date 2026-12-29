import Mettapedia.Combinatorics.WitnessRigidity.LabelInclusion

/-!
# A finite two-sided estimate for a union of negatively correlated events
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω L : Type*} [Fintype Ω] [Fintype L] {p : Ω → L → Prop}

def NegativePairs (p : Ω → L → Prop) :=
  ∀ a b, a ≠ b → (∑ w, tick (p w a ∧ p w b)) * Fintype.card Ω ≤
    (∑ w, tick (p w a)) * (∑ w, tick (p w b))

def hitEvents (p : Ω → L → Prop) (w : Ω) := ∑ a, tick (p w a)
def incidence (p : Ω → L → Prop) := ∑ w, hitEvents p w

namespace NegativePairs

omit [Fintype L] in
theorem pair (h : NegativePairs p) (a b : L) :
    (∑ w, tick (p w a) * tick (p w b)) * Fintype.card Ω ≤
      (∑ w, tick (p w a)) * ((∑ w, tick (p w b)) + tick (a=b) * Fintype.card Ω) := by
  by_cases hn : a = b
  · subst b
    simp only [← tick_and,and_self,tick_true trivial,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  simpa only [tick_and,tick_false hn,zero_mul,add_zero] using h a b hn

theorem row (h : NegativePairs p) (a : L) :
    (∑ w, tick (p w a) * hitEvents p w) * Fintype.card Ω ≤
      (∑ w, tick (p w a)) * (incidence p + Fintype.card Ω) := by
  have he (w : Ω) : tick (p w a) * hitEvents p w =
      ∑ b, tick (p w a) * tick (p w b) := mul_sum _ _ _
  simp_rw [he]
  rw [sum_comm,sum_mul]
  apply le_trans (sum_le_sum (s := univ) (fun b _ => h.pair a b))
  rw [← mul_sum,sum_add_distrib,← sum_mul,tick_total,one_mul,sum_comm]
  exact le_rfl

theorem moment (h : NegativePairs p) :
    (∑ w, hitEvents p w ^ 2) * Fintype.card Ω ≤
      incidence p * (incidence p + Fintype.card Ω) := by
  have he (w : Ω) : hitEvents p w ^ 2 =
      ∑ a, tick (p w a) * hitEvents p w := by rw [← sum_mul,sq];rfl
  simp_rw [he]
  rw [sum_comm,sum_mul]
  apply le_trans (sum_le_sum (s := univ) (fun a _ => h.row a))
  rw [← sum_mul,sum_comm]
  exact le_rfl

theorem union_lower (h : NegativePairs p) :
    incidence p * Fintype.card Ω ≤
      (∑ w, tick (∃ a, p w a)) * (incidence p + Fintype.card Ω) := by
  by_cases hz : incidence p = 0
  · simp [hz]
  let I := fun w => tick (∃ a, p w a)
  have he (w : Ω) : I w * hitEvents p w = hitEvents p w := by
    by_cases hw : ∃ a, p w a
    · simp [I,hw]
    push Not at hw
    simp [hitEvents,hw]
  have hi (w : Ω) : I w ^ 2 = I w := by by_cases hw : ∃ a, p w a <;> simp [I,hw]
  have hh := sum_mul_sq_le_sq_mul_sq univ I (hitEvents p)
  simp_rw [he,hi,show (∑ w, hitEvents p w) = incidence p from rfl] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  rw [← mul_assoc,← sq]
  apply le_trans (Nat.mul_le_mul_right _ hh)
  rw [mul_assoc,mul_left_comm (incidence p)]
  exact Nat.mul_le_mul_left _ h.moment

end NegativePairs

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
