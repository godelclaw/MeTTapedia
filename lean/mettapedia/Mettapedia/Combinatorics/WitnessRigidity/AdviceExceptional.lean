import Mettapedia.Combinatorics.WitnessRigidity.AdviceObservation

/-!
# Exceptional templates and visible input distributions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead
open scoped Classical

noncomputable section

variable {X Z Ω : Type*} [Fintype X] [Fintype Z] [Fintype Ω]
variable {μ : X → ℝ} {ν : Ω → ℝ} {f : X → Z} {enc : Ω → X → Z}

theorem lottery_bound (hv : Distribution ν) (hm : Distribution μ)
    (enc : Ω → X → Z) (P : Z → Prop) (good : Ω → Prop)
    {u δ : ℝ} (hu : u ≤ 1) (hd : bulk ν (fun w => ¬ good w) ≤ δ)
    (hp : ∀ w, good w → bulk μ (P ∘ enc w) ≤ u) :
    bulk (lottery ν μ enc) P ≤ u + (1-u)*δ := by
  rw [lottery_bulk]
  calc
    _ ≤ ∑ w, (ν w * u + (1-u) * keep ν (fun w => ¬ good w) w) := by
      refine sum_le_sum fun w _ => ?_
      by_cases hw : good w
      · simpa [keep,hw] using mul_le_mul_of_nonneg_left (hp w hw) (hv.pos w)
      have hh : bulk μ (P ∘ enc w) ≤ 1 :=
        (sum_le_sum (s := univ) (fun x _ => keep_le hm.pos _ x)).trans_eq hm.total
      simp only [keep,hw,not_false_eq_true,ite_true]
      exact (mul_le_mul_of_nonneg_left hh (hv.pos w)).trans_eq (by ring)
    _ = u + (1-u)*bulk ν (fun w => ¬ good w) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,hv.total,one_mul,bulk]
    _ ≤ _ := by gcongr

variable {J K : Type*} [Fintype J] {z : X → Bits J} {ok : Bits J → K → Prop}
variable {s b : ℕ} {u δ : ℝ}

theorem AnswerBound.observe (h : AnswerBound μ z ok s b u) :
    AnswerBound (AdviceChannel.observe μ z) id ok s b u := by
  intro Q _ M out hq hs
  rw [observed_bulk]
  exact h Q M out hq hs

theorem AnswerBound.lottery {p : Ω → X → Bits J} (hv : Distribution ν)
    (hm : Distribution μ) (good : Ω → Prop) (hu : u ≤ 1)
    (hd : bulk ν (fun w => ¬ good w) ≤ δ)
    (hp : ∀ w, good w → AnswerBound μ (p w) ok s b u) :
    AnswerBound (AdviceChannel.lottery ν μ p) id ok s b (u+(1-u)*δ) := by
  intro Q _ M out hq hs
  exact lottery_bound hv hm p _ good hu hd (fun w hw => hp w hw Q M out hq hs)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
