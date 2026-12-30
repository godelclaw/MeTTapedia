import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankTradeoff

/-!
# A finite anti-concentration bound for successful outputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace
open scoped Classical

noncomputable section

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

variable {s : ℕ}

variable {D : Finset K} {ε : ℝ}

theorem TraceLaw.retains [Nonempty I] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hb : 1/3+8*t*ε < mean μ (fun ω => hit (a ω ∈ D)))
    (hx : (weight x:ℝ) ≤ ε*Fintype.card I) :
    ∃ k ∈ D, Success (R (mute (heavy μ U t) x)) F k := by
  let y := mute (heavy μ U t) x
  by_contra! hbad
  let err (ω : Ω) := hit (Agrees (U ω) y ∧ ¬Success (R y) F (a ω))
  let diff (ω : Ω) := hit (¬Agrees (U ω) y)
  have he (ω : Ω) : hit (a ω ∈ D) ≤ err ω + diff ω := by
    by_cases hk : a ω ∈ D
    · by_cases ha : Agrees (U ω) y
      · simp [err,diff,hk,ha,hbad _ hk,y]
      simp [err,diff,hk,ha]
    rw [hit_false hk]
    exact add_nonneg (hit_nonneg _) (hit_nonneg _)
  apply hb.not_ge
  apply (mean_support (g := fun ω => err ω + diff ω)
    h.law (fun ω _ => he ω)).trans
  rw [mean_add]
  exact add_le_add (h.error _) (h.exposed ht hx)

def rate (v m k : ℕ) := (k:ℝ)*log (1+4*m/k)/(v*log (4/3))

/-- The probability of any designated set of successful blank answers
is controlled even when the distribution on answers is highly nonuniform. -/
theorem concentration [Nonempty I] [Fintype W] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hg : Sparse G s) (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hp : Promise G R F d) (hs : Signed R) (hk : ∀ k ∈ D, d ∈ F k) :
    mean μ (fun ω => hit (a ω ∈ D)) ≤
      1/3+8*t*rate (Fintype.card I) (Fintype.card W) D.card := by
  by_contra! hh
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hz : (0:ℝ) < log (4/3) := log_pos (by norm_num)
  let ε := rate (Fintype.card I) (Fintype.card W) D.card
  have he : 0 ≤ ε := by
    unfold ε rate
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (le_add_of_nonneg_right (by positivity)))) (by positivity)
  obtain ⟨T,C,hc⟩ := compile_gap hg hd hp hs (h.few_heavy ht) hk
    (fun _ hx => h.retains ht hh hx)
  have hl := fan_in hc he (by norm_num) (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (by norm_num) (show (Fintype.card ↥D:ℝ) ≤ D.card by simp)
  rw [show (1:ℝ)/(1-1/4) = 4/3 by norm_num,
    show (1/3:ℝ)/(1/3-1/4) = 4 by norm_num] at hl
  apply hl.not_ge
  unfold rate
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
