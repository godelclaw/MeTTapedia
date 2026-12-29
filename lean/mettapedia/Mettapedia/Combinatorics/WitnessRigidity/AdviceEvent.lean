import Mettapedia.Combinatorics.WitnessRigidity.AdviceVariational

/-!
# Information required to choose events of unequal probability
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {A X : Type*} [Fintype A] [Fintype X] {J : A → X → ℝ}
variable {E : A → X → Prop} {R : A → ℝ} {a : A} {x : X}

def odds (E : A → X → Prop) (R : A → ℝ) (p : ℝ) (a : A) (x : X) :=
  if E a x then p * Real.exp (R a) else 1-p

def score (E : A → X → Prop) (R : A → ℝ) (p : ℝ) (a : A) (x : X) :=
  if E a x then R a + Real.log p else Real.log (1-p)

/-- A different surprisal lower bound R may be used for each choice. -/
def Rare (μ : X → ℝ) (E : A → X → Prop) (R : A → ℝ) :=
  ∀ a, bulk μ (E a) * Real.exp (R a) ≤ 1

omit [Fintype A] in
theorem Rare.normalized {μ : X → ℝ} (h : Rare μ E R) (hd : Distribution μ)
    {p : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1-p) (a : A) :
    ∑ x, μ x * odds E R p a x ≤ 1 := by
  have he (x : X) : μ x * odds E R p a x ≤
      keep μ (E a) x * (p * Real.exp (R a)) + μ x * (1-p) := by
    by_cases hx : E a x
    · simp [odds,keep,hx,mul_nonneg (hd.pos x) hq]
    · simp [odds,keep,hx]
  apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,hd.total]
  change bulk μ (E a) * (p * Real.exp (R a)) + 1 * (1-p) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h a) hp]

theorem Joint.test (h : Joint J) (hr : Rare (input J) E R) :
    (∑ a, ∑ x, J a x * score E R (success J E) a x) ≤ information J := by
  have hp := h.nonneg E
  have hq : 0 ≤ 1 - success J E := (h.complement E) ▸ h.nonneg _
  apply h.variational (f := odds E R (success J E)) _ (hr.normalized h.inputs hp hq)
  · intro a x hx
    obtain ⟨hl,hu⟩ := h.event_cost E hx
    by_cases he : E a x
    · exact ⟨by simpa [odds,he] using mul_pos (hl he) (Real.exp_pos (R a)),
        by simp [odds,score,he,Real.log_mul (hl he).ne' (Real.exp_pos _).ne',add_comm]⟩
    · simp [odds,score,he,hu he]
  · intro a x
    unfold odds
    split
    · exact mul_nonneg hp (Real.exp_pos _).le
    · exact hq

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
